import RegisterAutomata.PSpace.Lang.Runtime.VMEncoding
import RegisterAutomata.PSpace.Machine.StmtSpace

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

inductive RestoreLetFrameLabel
  | clear | letTag | listOpen | scan | frameEnd | restore | fail
  deriving Fintype, DecidableEq

inductive RestoreLetFrameTok
  | none | letTag | listOpen | frameEnd | payload (tok : VTok) | other
  deriving Fintype, DecidableEq, Inhabited

structure RestoreLetFrameVar where
  tok : RestoreLetFrameTok
  present : Bool
  deriving Fintype, DecidableEq, Inhabited

private def restoreInit : RestoreLetFrameVar := ⟨.none, false⟩

private def classifyFrameTok {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} : Option (FrameTok P) → RestoreLetFrameTok
  | none => .none
  | some (.inl .letTag) => .letTag
  | some (.inl .frameEnd) => .frameEnd
  | some (.inr (.inr tok)) => .payload tok
  | some _ => .other

private def RestoreLetFrameVar.isLetTag : RestoreLetFrameVar → Bool
  | ⟨.letTag, _⟩ => true
  | _ => false

private def RestoreLetFrameVar.isListOpen : RestoreLetFrameVar → Bool
  | ⟨.payload .listOpen, _⟩ => true
  | _ => false

private def RestoreLetFrameVar.isFrameEnd : RestoreLetFrameVar → Bool
  | ⟨.frameEnd, _⟩ => true
  | _ => false

private def RestoreLetFrameVar.isPayload : RestoreLetFrameVar → Bool
  | ⟨.payload _, _⟩ => true
  | _ => false

private def RestoreLetFrameVar.payload : RestoreLetFrameVar → VTok
  | ⟨.payload tok, _⟩ => tok
  | _ => .close

private def RestoreLetFrameVar.isOpen (var : RestoreLetFrameVar) : Bool :=
  match var.payload with
  | .natOpen | .listOpen => true
  | _ => false

private def RestoreLetFrameVar.isClose (var : RestoreLetFrameVar) : Bool :=
  match var.payload with
  | .close => true
  | _ => false

private def payloadFrameTok {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (tok : VTok) : FrameTok P := .inr (.inr tok)

/-- A finite, runtime-input-independent transducer whose success theorem below
is for canonical typed `encodeFrame` input.  It checks the outer `letTag`, list
delimiters, payload wrappers, and `frameEnd`; mismatches there enter the
nonhalting `fail` label.  It does not validate the full internal `V`/natural
number syntax of an otherwise wrapped, delimiter-balanced `VTok` payload. -/
def restoreLetFrameProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := RestoreLetFrameLabel
  Var := RestoreLetFrameVar
  main := .clear
  initial := restoreInit
  code
    | .clear =>
        .peek .env (fun var tok => ⟨var.tok, tok.isSome⟩)
          (.branch (fun var => var.present)
            (.pop .env (fun var _ => var)
              (.load (fun _ => restoreInit) (.goto fun _ => .clear)))
            (.load (fun _ => restoreInit) (.goto fun _ => .letTag)))
    | .letTag =>
        .peek .frames (fun _ tok => ⟨classifyFrameTok tok, false⟩)
          (.branch RestoreLetFrameVar.isLetTag
            (.pop .frames (fun var _ => var)
              (.load (fun _ => restoreInit) (.goto fun _ => .listOpen)))
            (.goto fun _ => .fail))
    | .listOpen =>
        .peek .frames (fun _ tok => ⟨classifyFrameTok tok, false⟩)
          (.branch RestoreLetFrameVar.isListOpen
            (.pop .frames (fun var _ => var)
              (.load (fun _ => restoreInit) (.goto fun _ => .scan)))
            (.goto fun _ => .fail))
    | .scan => by
        let nextScan : TM2.Stmt (vmLayout P).Γ RestoreLetFrameLabel
            RestoreLetFrameVar :=
          .load (fun _ => restoreInit) (.goto fun _ => .scan)
        let nestedClose : TM2.Stmt (vmLayout P).Γ RestoreLetFrameLabel
            RestoreLetFrameVar :=
          .pop .depth (fun var _ => var)
            (.push .restore (fun var => var.payload) nextScan)
        let rootClose : TM2.Stmt (vmLayout P).Γ RestoreLetFrameLabel
            RestoreLetFrameVar :=
          .load (fun _ => restoreInit) (.goto fun _ => .frameEnd)
        let close : TM2.Stmt (vmLayout P).Γ RestoreLetFrameLabel
            RestoreLetFrameVar :=
          .peek .depth (fun var top => ⟨var.tok, top.isSome⟩)
            (.branch (fun var => var.present) nestedClose rootClose)
        let afterPayload : TM2.Stmt (vmLayout P).Γ RestoreLetFrameLabel
            RestoreLetFrameVar :=
          .branch RestoreLetFrameVar.isOpen
            (.push .restore (fun var => var.payload)
              (.push .depth (fun _ => ()) nextScan))
            (.branch RestoreLetFrameVar.isClose close
              (.push .restore (fun var => var.payload) nextScan))
        exact .peek .frames (fun _ tok => ⟨classifyFrameTok tok, false⟩)
          (.branch RestoreLetFrameVar.isPayload
            (.pop .frames (fun var _ => var) afterPayload)
            (.goto fun _ => .fail))
    | .frameEnd =>
        .peek .frames (fun _ tok => ⟨classifyFrameTok tok, false⟩)
          (.branch RestoreLetFrameVar.isFrameEnd
            (.pop .frames (fun var _ => var)
              (.load (fun _ => restoreInit) (.goto fun _ => .restore)))
            (.goto fun _ => .fail))
    | .restore =>
        .peek .restore (fun var tok => ⟨var.tok, tok.isSome⟩)
          (.branch (fun var => var.present)
            (.pop .restore (fun var tok =>
              ⟨match tok with
                | some value => .payload value
                | none => .none, false⟩)
              (.push .env (fun var => var.payload)
                (.load (fun _ => restoreInit) (.goto fun _ => .restore))))
            (.load (fun _ => restoreInit) .halt))
    | .fail => .goto fun _ => .fail

def restoreLetFrameTime (current saved : List V) : Nat :=
  (encodeValues current).length + 2 * (encodeValues saved).length + 6

private def restoreStacks {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values restore : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) : Stacks (vmLayout P)
  | .input => input
  | .output => output
  | .env => env
  | .values => values
  | .restore => restore
  | .copy => []
  | .depth => depth
  | .frames => frames

private abbrev RestoreCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) := (compile (restoreLetFrameProg P)).Cfg

private def restoreCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (label : Option RestoreLetFrameLabel)
    (input output : List Bool) (env values restore : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) : RestoreCfg P where
  l := label
  var := restoreInit
  stk := restoreStacks P input output env values restore depth frames

private def restoreRunFrom {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (cfg : RestoreCfg P) (time : Nat) : Option (RestoreCfg P) :=
  (fun current => current.bind (compile (restoreLetFrameProg P)).step)^[time]
    (some cfg)

private theorem runFrom_one {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {a b : RestoreCfg P}
    (step : (compile (restoreLetFrameProg P)).step a = some b) :
    restoreRunFrom P a 1 = some b := by
  simpa [restoreRunFrom] using step

private theorem runFrom_add {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {a b c : RestoreCfg P} {m n : Nat}
    (left : restoreRunFrom P a m = some b)
    (right : restoreRunFrom P b n = some c) :
    restoreRunFrom P a (m + n) = some c := by
  rw [restoreRunFrom, Nat.add_comm, Function.iterate_add_apply]
  rw [show (fun current => current.bind
      (compile (restoreLetFrameProg P)).step)^[m] (some a) = some b by
    simpa [restoreRunFrom] using left]
  simpa [restoreRunFrom] using right

private theorem step_clear_cons {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (tok : VTok) (input output : List Bool)
    (env values restore : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (restoreLetFrameProg P)).step
      (restoreCfg P (some .clear) input output (tok :: env) values restore depth frames) =
    some (restoreCfg P (some .clear) input output env values restore depth frames) := by
  simp [restoreLetFrameProg, restoreCfg, restoreStacks, restoreInit, compile,
    vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_clear_nil {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (values restore : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) :
    (compile (restoreLetFrameProg P)).step
      (restoreCfg P (some .clear) input output [] values restore depth frames) =
    some (restoreCfg P (some .letTag) input output [] values restore depth frames) := by
  simp [restoreLetFrameProg, restoreCfg, restoreStacks, restoreInit, compile,
    vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  rfl

private theorem step_letTag {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values restore : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) :
    (compile (restoreLetFrameProg P)).step
      (restoreCfg P (some .letTag) input output env values restore depth
        (.inl .letTag :: frames)) =
    some (restoreCfg P (some .listOpen) input output env values restore depth frames) := by
  simp [restoreLetFrameProg, restoreCfg, restoreStacks, restoreInit,
    classifyFrameTok, RestoreLetFrameVar.isLetTag, compile, vmLayout,
    VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_listOpen {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values restore : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) :
    (compile (restoreLetFrameProg P)).step
      (restoreCfg P (some .listOpen) input output env values restore depth
        (payloadFrameTok .listOpen :: frames)) =
    some (restoreCfg P (some .scan) input output env values restore depth frames) := by
  simp [restoreLetFrameProg, restoreCfg, restoreStacks, restoreInit,
    payloadFrameTok, classifyFrameTok, RestoreLetFrameVar.isListOpen, compile,
    vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_scan_open {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (tok : VTok) (htok : tok = .natOpen ∨ tok = .listOpen)
    (input output : List Bool) (env values restore : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) :
    (compile (restoreLetFrameProg P)).step
      (restoreCfg P (some .scan) input output env values restore depth
        (payloadFrameTok tok :: frames)) =
    some (restoreCfg P (some .scan) input output env values (tok :: restore)
      (() :: depth) frames) := by
  rcases htok with rfl | rfl <;>
    simp [restoreLetFrameProg, restoreCfg, restoreStacks, restoreInit,
      payloadFrameTok, classifyFrameTok, RestoreLetFrameVar.isPayload,
      RestoreLetFrameVar.payload, RestoreLetFrameVar.isOpen,
      RestoreLetFrameVar.isClose, compile, vmLayout, VMKey.Alphabet,
      Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext key <;> cases key <;> rfl

private theorem step_scan_bit {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (bit : Bool) (input output : List Bool)
    (env values restore : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (restoreLetFrameProg P)).step
      (restoreCfg P (some .scan) input output env values restore depth
        (payloadFrameTok (.bit bit) :: frames)) =
    some (restoreCfg P (some .scan) input output env values (.bit bit :: restore)
      depth frames) := by
  simp [restoreLetFrameProg, restoreCfg, restoreStacks, restoreInit,
    payloadFrameTok, classifyFrameTok, RestoreLetFrameVar.isPayload,
    RestoreLetFrameVar.payload, RestoreLetFrameVar.isOpen,
    RestoreLetFrameVar.isClose, compile, vmLayout, VMKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_scan_close_nested {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values restore : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) :
    (compile (restoreLetFrameProg P)).step
      (restoreCfg P (some .scan) input output env values restore (() :: depth)
        (payloadFrameTok .close :: frames)) =
    some (restoreCfg P (some .scan) input output env values (.close :: restore)
      depth frames) := by
  simp [restoreLetFrameProg, restoreCfg, restoreStacks, restoreInit,
    payloadFrameTok, classifyFrameTok, RestoreLetFrameVar.isPayload,
    RestoreLetFrameVar.payload, RestoreLetFrameVar.isOpen,
    RestoreLetFrameVar.isClose, compile, vmLayout, VMKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_scan_close_root {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values restore : List VTok)
    (frames : List (FrameTok P)) :
    (compile (restoreLetFrameProg P)).step
      (restoreCfg P (some .scan) input output env values restore []
        (payloadFrameTok .close :: frames)) =
    some (restoreCfg P (some .frameEnd) input output env values restore [] frames) := by
  simp [restoreLetFrameProg, restoreCfg, restoreStacks, restoreInit,
    payloadFrameTok, classifyFrameTok, RestoreLetFrameVar.isPayload,
    RestoreLetFrameVar.payload, RestoreLetFrameVar.isOpen,
    RestoreLetFrameVar.isClose, compile, vmLayout, VMKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_frameEnd {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values restore : List VTok)
    (frames : List (FrameTok P)) :
    (compile (restoreLetFrameProg P)).step
      (restoreCfg P (some .frameEnd) input output env values restore []
        (.inl .frameEnd :: frames)) =
    some (restoreCfg P (some .restore) input output env values restore [] frames) := by
  simp [restoreLetFrameProg, restoreCfg, restoreStacks, restoreInit,
    classifyFrameTok, RestoreLetFrameVar.isFrameEnd, compile, vmLayout,
    VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_restore_cons {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (tok : VTok) (input output : List Bool)
    (env values restore : List VTok) (frames : List (FrameTok P)) :
    (compile (restoreLetFrameProg P)).step
      (restoreCfg P (some .restore) input output env values (tok :: restore) [] frames) =
    some (restoreCfg P (some .restore) input output (tok :: env) values restore [] frames) := by
  simp [restoreLetFrameProg, restoreCfg, restoreStacks, restoreInit,
    RestoreLetFrameVar.payload, compile, vmLayout, VMKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_restore_nil {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List VTok)
    (frames : List (FrameTok P)) :
    (compile (restoreLetFrameProg P)).step
      (restoreCfg P (some .restore) input output env values [] [] frames) =
    some (restoreCfg P none input output env values [] [] frames) := by
  simp [restoreLetFrameProg, restoreCfg, restoreStacks, restoreInit, compile,
    vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  rfl

private theorem clear_all {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (source : List VTok) (input output : List Bool)
    (values restore : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    restoreRunFrom P
      (restoreCfg P (some .clear) input output source values restore depth frames)
      source.length =
    some (restoreCfg P (some .clear) input output [] values restore depth frames) := by
  induction source with
  | nil => simp [restoreRunFrom, restoreCfg]
  | cons tok source ih =>
      rw [List.length_cons, show source.length + 1 = 1 + source.length by omega]
      exact runFrom_add (runFrom_one
        (step_clear_cons P tok input output source values restore depth frames)) ih

private theorem scanBits {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (bits : List Bool)
    (tail : List (FrameTok P)) (input output : List Bool)
    (env values restore : List VTok) (depth : List Unit) :
    restoreRunFrom P
      (restoreCfg P (some .scan) input output env values restore depth
        ((bits.map VTok.bit).map payloadFrameTok ++ tail)) bits.length =
    some (restoreCfg P (some .scan) input output env values
      ((bits.map VTok.bit).reverse ++ restore) depth tail) := by
  induction bits generalizing restore with
  | nil => simp [restoreRunFrom, restoreCfg]
  | cons bit bits ih =>
      simp only [List.map_cons, List.cons_append, List.length_cons]
      rw [show bits.length + 1 = 1 + bits.length by omega]
      apply runFrom_add
      · exact runFrom_one
          (step_scan_bit P bit input output env values restore depth _)
      · simpa [List.reverse_cons, List.append_assoc] using ih (.bit bit :: restore)

mutual
  private theorem scanV {F : Type} [Fintype F] [DecidableEq F]
      (P : Program F) (value : V)
      (tail : List (FrameTok P)) (input output : List Bool)
      (env values restore : List VTok) (depth : List Unit) :
      restoreRunFrom P
        (restoreCfg P (some .scan) input output env values restore depth
          ((encodeV value).map payloadFrameTok ++ tail)) (encodeV value).length =
      some (restoreCfg P (some .scan) input output env values
        ((encodeV value).reverse ++ restore) depth tail) := by
    cases value with
    | nat n =>
        have hopen := runFrom_one (step_scan_open P .natOpen (Or.inl rfl)
          input output env values restore depth
          ((encodeNatPayload n).map payloadFrameTok ++
            payloadFrameTok .close :: tail))
        have hbits := scanBits P (BinaryCodec.writeNat n)
          (payloadFrameTok .close :: tail) input output env values
          (.natOpen :: restore) (() :: depth)
        have hclose := runFrom_one (step_scan_close_nested P input output env values
          ((encodeNatPayload n).reverse ++ .natOpen :: restore) depth tail)
        have run := runFrom_add hopen (runFrom_add hbits hclose)
        simpa [encodeV, encodeNatPayload, List.map_append, List.reverse_append,
          List.append_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using run
    | list items =>
        have hopen := runFrom_one (step_scan_open P .listOpen (Or.inr rfl)
          input output env values restore depth
          ((items.flatMap encodeV).map payloadFrameTok ++
            payloadFrameTok .close :: tail))
        have hitems := scanValues P items (payloadFrameTok .close :: tail)
          input output env values
          (.listOpen :: restore) (() :: depth)
        have hclose := runFrom_one (step_scan_close_nested P input output env values
          ((items.flatMap encodeV).reverse ++ .listOpen :: restore) depth tail)
        have run := runFrom_add hopen (runFrom_add hitems hclose)
        simpa [encodeV, List.map_append, List.reverse_append, List.append_assoc,
          Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using run

  private theorem scanValues {F : Type} [Fintype F] [DecidableEq F]
      (P : Program F) (items : List V)
      (tail : List (FrameTok P)) (input output : List Bool)
      (env values restore : List VTok) (depth : List Unit) :
      restoreRunFrom P
        (restoreCfg P (some .scan) input output env values restore depth
          ((items.flatMap encodeV).map payloadFrameTok ++ tail))
        (items.flatMap encodeV).length =
      some (restoreCfg P (some .scan) input output env values
        ((items.flatMap encodeV).reverse ++ restore) depth tail) := by
    cases items with
    | nil => simp [restoreRunFrom, restoreCfg]
    | cons value items =>
        simp only [List.flatMap_cons, List.length_append, List.map_append]
        apply runFrom_add
        · simpa [List.append_assoc] using scanV P value
            ((items.flatMap encodeV).map payloadFrameTok ++ tail)
            input output env values restore depth
        · simpa [List.reverse_append, List.append_assoc] using
            scanValues P items tail input output env values
              ((encodeV value).reverse ++ restore) depth
end

private theorem restore_all {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (source : List VTok) (input output : List Bool)
    (env values : List VTok) (frames : List (FrameTok P)) :
    restoreRunFrom P
      (restoreCfg P (some .restore) input output env values source [] frames)
      source.length =
    some (restoreCfg P (some .restore) input output
      (source.reverse ++ env) values [] [] frames) := by
  induction source generalizing env with
  | nil => simp [restoreRunFrom, restoreCfg]
  | cons tok source ih =>
      rw [List.length_cons, show source.length + 1 = 1 + source.length by omega]
      apply runFrom_add
      · exact runFrom_one
          (step_restore_cons P tok input output env values source frames)
      · simpa [List.reverse_cons, List.append_assoc] using ih (tok :: env)

private theorem boundary_as_restoreStacks {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List V)
    (frames : List (Frame P)) :
    vmBoundaryStacks P input output env values frames =
      restoreStacks P input output (encodeValues env) (encodeValues values)
        [] [] (encodeFrames P frames) := by
  funext key
  cases key <;> rfl

private theorem let_frame_tokens {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (saved : List V) (tail : List (Frame P)) :
    encodeFrames P (.letE saved :: tail) =
      .inl .letTag :: payloadFrameTok .listOpen ::
        (encodeValues saved).map payloadFrameTok ++
          payloadFrameTok .close :: .inl .frameEnd :: encodeFrames P tail := by
  simp only [encodeFrames, List.flatMap_cons, encodeFrame]
  change (.inl .letTag ::
      ((encodeV (.list saved)).map
        (fun tok => (Sum.inr (Sum.inr tok) : FrameTok P)) ++ [.inl .frameEnd])) ++
      encodeFrames P tail = _
  have hmap :
      (saved.flatMap encodeV).map
          (fun tok => (Sum.inr (Sum.inr tok) : FrameTok P)) =
        (saved.flatMap encodeV).map payloadFrameTok := by
    rfl
  simp only [encodeV, List.map_append, List.map_cons, List.map_nil]
  rw [hmap]
  simp [encodeValues, encodeFrames, payloadFrameTok, List.append_assoc]

theorem restoreLetFrame_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (current saved values : List V)
    (input output : List Bool) (tail : List (Frame P)) :
    machineRun (restoreLetFrameProg P)
      (vmBoundaryStacks P input output current values (.letE saved :: tail))
      (restoreLetFrameTime current saved) =
    some (haltCfg (restoreLetFrameProg P)
      (vmBoundaryStacks P input output saved values tail)) := by
  rw [boundary_as_restoreStacks, boundary_as_restoreStacks, let_frame_tokens]
  change restoreRunFrom P
    (restoreCfg P (some .clear) input output (encodeValues current)
      (encodeValues values) [] []
      (.inl .letTag :: payloadFrameTok .listOpen ::
        (encodeValues saved).map payloadFrameTok ++ payloadFrameTok .close ::
          .inl .frameEnd :: encodeFrames P tail))
    (restoreLetFrameTime current saved) =
      some (restoreCfg P none input output (encodeValues saved)
        (encodeValues values) [] [] (encodeFrames P tail))
  have hclear := clear_all P (encodeValues current) input output
    (encodeValues values) [] []
    (.inl .letTag :: payloadFrameTok .listOpen ::
      (encodeValues saved).map payloadFrameTok ++ payloadFrameTok .close ::
        .inl .frameEnd :: encodeFrames P tail)
  have hclearNil := runFrom_one (step_clear_nil P input output
    (encodeValues values) [] []
    (.inl .letTag :: payloadFrameTok .listOpen ::
      (encodeValues saved).map payloadFrameTok ++ payloadFrameTok .close ::
        .inl .frameEnd :: encodeFrames P tail))
  have htag := runFrom_one (step_letTag P input output []
    (encodeValues values) [] []
    (payloadFrameTok .listOpen :: (encodeValues saved).map payloadFrameTok ++
      payloadFrameTok .close :: .inl .frameEnd :: encodeFrames P tail))
  have hopen := runFrom_one (step_listOpen P input output []
    (encodeValues values) [] []
    ((encodeValues saved).map payloadFrameTok ++ payloadFrameTok .close ::
      .inl .frameEnd :: encodeFrames P tail))
  have hscan := scanValues P saved
    (payloadFrameTok .close :: .inl .frameEnd :: encodeFrames P tail)
    input output [] (encodeValues values) [] []
  have hscan' : restoreRunFrom P
      (restoreCfg P (some .scan) input output [] (encodeValues values) [] []
        ((encodeValues saved).map payloadFrameTok ++ payloadFrameTok .close ::
          .inl .frameEnd :: encodeFrames P tail))
      (encodeValues saved).length =
    some (restoreCfg P (some .scan) input output [] (encodeValues values)
      (encodeValues saved).reverse []
      (payloadFrameTok .close :: .inl .frameEnd :: encodeFrames P tail)) := by
    simpa [encodeValues] using hscan
  have hclose := runFrom_one (step_scan_close_root P input output []
    (encodeValues values) (encodeValues saved).reverse
    (.inl .frameEnd :: encodeFrames P tail))
  have hend := runFrom_one (step_frameEnd P input output []
    (encodeValues values) (encodeValues saved).reverse (encodeFrames P tail))
  have hrestore := restore_all P (encodeValues saved).reverse input output []
    (encodeValues values) (encodeFrames P tail)
  have hrestore' : restoreRunFrom P
      (restoreCfg P (some .restore) input output [] (encodeValues values)
        (encodeValues saved).reverse [] (encodeFrames P tail))
      (encodeValues saved).length =
    some (restoreCfg P (some .restore) input output (encodeValues saved)
      (encodeValues values) [] [] (encodeFrames P tail)) := by
    simpa using hrestore
  have hhalt := runFrom_one (step_restore_nil P input output
    (encodeValues saved) (encodeValues values) (encodeFrames P tail))
  have run := runFrom_add hclear (runFrom_add hclearNil
    (runFrom_add htag (runFrom_add hopen (runFrom_add hscan'
      (runFrom_add hclose (runFrom_add hend (runFrom_add hrestore' hhalt)))))))
  have htime : restoreLetFrameTime current saved =
      (encodeValues current).length +
        (1 + (1 + (1 + ((encodeValues saved).length +
          (1 + (1 + ((encodeValues saved).length + 1))))))) := by
    unfold restoreLetFrameTime
    omega
  rw [htime]
  exact run

theorem restoreLetFrame_after_halt {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (current saved values : List V)
    (input output : List Bool) (tail : List (Frame P)) :
    machineRun (restoreLetFrameProg P)
      (vmBoundaryStacks P input output current values (.letE saved :: tail))
      (restoreLetFrameTime current saved + 1) = none := by
  rw [machineRun_succ, restoreLetFrame_run]
  rfl

private theorem restoreLetFrame_maxPushes {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (label : RestoreLetFrameLabel) :
    ((restoreLetFrameProg P).code label).maxPushes ≤ 2 := by
  cases label <;>
    simp [restoreLetFrameProg, Turing.TM2.Stmt.maxPushes]

private theorem restoreLetFrame_total_at
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (current saved values : List V)
    (input output : List Bool) (tail : List (Frame P))
    (time : Nat) (cfg : RestoreCfg P)
    (run : machineRun (restoreLetFrameProg P)
      (vmBoundaryStacks P input output current values (.letE saved :: tail))
      time = some cfg) :
    total (vmLayout P) cfg.stk ≤
      total (vmLayout P)
        (vmBoundaryStacks P input output current values (.letE saved :: tail)) +
        2 * time := by
  induction time generalizing cfg with
  | zero =>
      rw [machineRun_zero] at run
      have hcfg := Option.some.inj run
      subst cfg
      simp [startCfg]
  | succ time ih =>
      rw [machineRun_succ] at run
      cases previous : machineRun (restoreLetFrameProg P)
          (vmBoundaryStacks P input output current values (.letE saved :: tail))
          time with
      | none => simp [previous] at run
      | some before =>
          have step : (compile (restoreLetFrameProg P)).step before = some cfg := by
            simpa [previous] using run
          rcases before with ⟨label, var, stk⟩
          cases label with
          | none => simp [Turing.TM2.step] at step
          | some label =>
              have hgrowth := prog_step_total_le (restoreLetFrameProg P)
                label var stk cfg step
              have hpush := restoreLetFrame_maxPushes P label
              have hbefore := ih ⟨some label, var, stk⟩ previous
              have hbefore' : total (vmLayout P) stk ≤
                  total (vmLayout P)
                    (vmBoundaryStacks P input output current values
                      (.letE saved :: tail)) + 2 * time := by
                simpa using hbefore
              omega

theorem restoreLetFrame_exec {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (current saved values : List V)
    (input output : List Bool) (tail : List (Frame P)) :
    Exec (restoreLetFrameProg P)
      (vmBoundaryStacks P input output current values (.letE saved :: tail))
      (vmBoundaryStacks P input output saved values tail)
      (restoreLetFrameTime current saved)
      (total (vmLayout P)
          (vmBoundaryStacks P input output current values (.letE saved :: tail)) +
        2 * restoreLetFrameTime current saved) := by
  constructor
  · exact restoreLetFrame_run P current saved values input output tail
  · intro time cfg run
    have htime : time ≤ restoreLetFrameTime current saved := by
      by_contra hle
      have hlate : restoreLetFrameTime current saved + 1 ≤ time := by omega
      have hnone := machineRun_none_of_le (restoreLetFrameProg P)
        (vmBoundaryStacks P input output current values (.letE saved :: tail))
        (restoreLetFrame_after_halt P current saved values input output tail) hlate
      rw [run] at hnone
      contradiction
    exact (restoreLetFrame_total_at P current saved values input output tail
      time cfg run).trans (by omega)

end RegisterAutomata.PSpace.Lang.Runtime
