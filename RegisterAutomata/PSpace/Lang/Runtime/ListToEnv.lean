import RegisterAutomata.PSpace.Lang.Runtime.OpenFoldFrameMove

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

inductive ListToEnvLabel
  | start | scan | emit | fail
  deriving Fintype, DecidableEq

/-- Move the contents of the list on top of `values` onto `env`, keeping their
order and dropping the outer list brackets.  The restore tape holds the
contents reversed between the scan and the emit phase. -/
def listToEnvProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := ListToEnvLabel
  Var := OpenFoldVar
  main := .start
  initial := openFoldInit
  code
    | .start =>
        .peek .values (fun _ tok =>
          ⟨match tok with | some value => .payload value | none => .none,
            tok.isSome⟩)
          (.branch OpenFoldVar.isListOpen
            (.pop .values (fun var _ => var)
              (.push .depth (fun _ => ())
                (.load (fun _ => openFoldInit) (.goto fun _ => .scan))))
            (openFoldFail .fail))
    | .scan => by
        let again : TM2.Stmt (vmLayout P).Γ ListToEnvLabel OpenFoldVar :=
          .load (fun _ => openFoldInit) (.goto fun _ => .scan)
        let toEmit : TM2.Stmt (vmLayout P).Γ ListToEnvLabel OpenFoldVar :=
          .load (fun _ => openFoldInit) (.goto fun _ => .emit)
        let close : TM2.Stmt (vmLayout P).Γ ListToEnvLabel OpenFoldVar :=
          .pop .depth (fun var _ => var)
            (.peek .depth (fun var top => ⟨var.tok, top.isSome⟩)
              (.branch (fun var => var.present)
                (.push .restore (fun _ => .close) again)
                toEmit))
        let after : TM2.Stmt (vmLayout P).Γ ListToEnvLabel OpenFoldVar :=
          .branch OpenFoldVar.isOpen
            (.push .restore OpenFoldVar.payload
              (.push .depth (fun _ => ()) again))
            (.branch OpenFoldVar.isClose close
              (.push .restore OpenFoldVar.payload again))
        exact .peek .values (fun _ tok =>
          ⟨match tok with | some value => .payload value | none => .none,
            tok.isSome⟩)
          (.branch OpenFoldVar.isPayload
            (.pop .values (fun var _ => var) after)
            (openFoldFail .fail))
    | .emit =>
        .peek .restore (fun _ tok =>
          ⟨match tok with | some value => .payload value | none => .none,
            tok.isSome⟩)
          (.branch (fun var => var.present)
            (.pop .restore (fun var _ => var)
              (.push .env OpenFoldVar.payload
                (.load (fun _ => openFoldInit) (.goto fun _ => .emit))))
            (.load (fun _ => openFoldInit) .halt))
    | .fail => .goto fun _ => .fail

private def listCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (label : Option ListToEnvLabel) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) : (compile (listToEnvProg P)).Cfg where
  l := label
  var := openFoldInit
  stk := openFoldStacks P input output env values restore copy depth frames

macro "list_step_simp" : tactic =>
  `(tactic| (simp [listToEnvProg, listCfg, openFoldStacks, openFoldInit,
    OpenFoldVar.isListOpen, OpenFoldVar.isPayload, OpenFoldVar.isOpen,
    OpenFoldVar.isClose, OpenFoldVar.payload, compile, vmLayout,
    VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]))

private theorem listStep_start {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env values restore copy : List VTok) (frames : List (FrameTok P)) :
    (compile (listToEnvProg P)).step
      (listCfg P (some .start) input output env (.listOpen :: values) restore
        copy [] frames) =
    some (listCfg P (some .scan) input output env values restore copy [()]
      frames) := by
  list_step_simp <;>
  congr 3 <;> funext key <;> cases key <;> rfl

private theorem listStep_bit {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (b : Bool) (input output : List Bool)
    (env values restore copy : List VTok) (d : List Unit)
    (frames : List (FrameTok P)) :
    (compile (listToEnvProg P)).step
      (listCfg P (some .scan) input output env (.bit b :: values) restore copy d
        frames) =
    some (listCfg P (some .scan) input output env values (.bit b :: restore)
      copy d frames) := by
  list_step_simp <;>
  congr 3 <;> funext key <;> cases key <;> rfl

private theorem listStep_open {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (tok : VTok) (htok : tok = .natOpen ∨ tok = .listOpen)
    (input output : List Bool) (env values restore copy : List VTok)
    (d : List Unit) (frames : List (FrameTok P)) :
    (compile (listToEnvProg P)).step
      (listCfg P (some .scan) input output env (tok :: values) restore copy d
        frames) =
    some (listCfg P (some .scan) input output env values (tok :: restore) copy
      (() :: d) frames) := by
  rcases htok with rfl | rfl <;> list_step_simp <;>
  congr 3 <;> funext key <;> cases key <;> rfl

private theorem listStep_closeNested {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env values restore copy : List VTok) (d : List Unit)
    (frames : List (FrameTok P)) :
    (compile (listToEnvProg P)).step
      (listCfg P (some .scan) input output env (.close :: values) restore copy
        (() :: () :: d) frames) =
    some (listCfg P (some .scan) input output env values (.close :: restore)
      copy (() :: d) frames) := by
  list_step_simp <;>
  congr 3 <;> funext key <;> cases key <;> rfl

private theorem listStep_closeRoot {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env values restore copy : List VTok) (frames : List (FrameTok P)) :
    (compile (listToEnvProg P)).step
      (listCfg P (some .scan) input output env (.close :: values) restore copy
        [()] frames) =
    some (listCfg P (some .emit) input output env values restore copy []
      frames) := by
  list_step_simp <;>
  congr 3 <;> funext key <;> cases key <;> rfl

private theorem listStep_emitCons {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (tok : VTok) (input output : List Bool)
    (env values restore copy : List VTok) (frames : List (FrameTok P)) :
    (compile (listToEnvProg P)).step
      (listCfg P (some .emit) input output env values (tok :: restore) copy []
        frames) =
    some (listCfg P (some .emit) input output (tok :: env) values restore copy
      [] frames) := by
  list_step_simp <;>
  congr 3 <;> funext key <;> cases key <;> rfl

private theorem listStep_emitNil {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env values copy : List VTok) (frames : List (FrameTok P)) :
    (compile (listToEnvProg P)).step
      (listCfg P (some .emit) input output env values [] copy [] frames) =
    some (listCfg P none input output env values [] copy [] frames) := by
  list_step_simp <;> rfl

private def listScan {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env copy : List VTok)
    (frames : List (FrameTok P)) :
    ScanSystem (compile (listToEnvProg P)).Cfg VTok id where
  step := (compile (listToEnvProg P)).step
  scanCfg src snk d :=
    listCfg P (some .scan) input output env src snk copy d frames
  bit b src snk d := listStep_bit P b input output env src snk copy d frames
  opn tok htok src snk d :=
    listStep_open P tok htok input output env src snk copy d frames
  closeNested src snk d :=
    listStep_closeNested P input output env src snk copy d frames

private theorem listEmit_loop {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (toks : List VTok) (input output : List Bool)
    (env values copy : List VTok) (frames : List (FrameTok P)) :
    (listScan P input output [] copy frames).runFrom
      (listCfg P (some .emit) input output env values toks copy [] frames)
      toks.length =
    some (listCfg P (some .emit) input output (toks.reverse ++ env) values []
      copy [] frames) := by
  induction toks generalizing env with
  | nil => simp [ScanSystem.runFrom]
  | cons tok toks ih =>
      simp only [List.length_cons]
      rw [show toks.length + 1 = 1 + toks.length by omega]
      apply ScanSystem.runFrom_add
      · exact ScanSystem.runFrom_one _
          (listStep_emitCons P tok input output env values toks copy frames)
      · simpa [List.reverse_cons, List.append_assoc] using ih (tok :: env)

private theorem listHalt_eq {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    haltCfg (listToEnvProg P)
      (openFoldStacks P input output env values restore copy depth frames) =
    listCfg P none input output env values restore copy depth frames := rfl

/-- The contents of the list on top of `values` move onto `env`, in order, in
`2 * |contents| + 3` steps; the outer brackets are dropped. -/
theorem listToEnv_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (xs : List V) (rest : List VTok) (input output : List Bool)
    (env copy : List VTok) (frames : List (FrameTok P)) :
    machineRun (listToEnvProg P)
      (openFoldStacks P input output env (encodeV (.list xs) ++ rest) [] copy []
        frames)
      (2 * (encodeValues xs).length + 3) =
    some (haltCfg (listToEnvProg P)
      (openFoldStacks P input output (encodeValues xs ++ env) rest [] copy []
        frames)) := by
  have hstart : (listScan P input output [] copy frames).runFrom
      (listCfg P (some .start) input output env
        (.listOpen :: (encodeValues xs ++ .close :: rest)) [] copy [] frames) 1 =
      some (listCfg P (some .scan) input output env
        (encodeValues xs ++ .close :: rest) [] copy [()] frames) :=
    ScanSystem.runFrom_one _ (listStep_start P input output env _ [] copy frames)
  have hscan : (listScan P input output [] copy frames).runFrom
      (listCfg P (some .scan) input output env
        (encodeValues xs ++ .close :: rest) [] copy [()] frames)
      (encodeValues xs).length =
      some (listCfg P (some .scan) input output env (.close :: rest)
        (encodeValues xs).reverse copy [()] frames) := by
    have h := ScanSystem.scanValues_nested
      (listScan P input output env copy frames) xs (.close :: rest) [] []
    simp only [List.map_id, List.append_nil] at h
    exact h
  have hroot : (listScan P input output [] copy frames).runFrom
      (listCfg P (some .scan) input output env (.close :: rest)
        ((encodeValues xs).reverse) copy [()] frames) 1 =
      some (listCfg P (some .emit) input output env rest
        ((encodeValues xs).reverse) copy [] frames) :=
    ScanSystem.runFrom_one _
      (listStep_closeRoot P input output env rest _ copy frames)
  have hemit := listEmit_loop P (encodeValues xs).reverse input output env rest
    copy frames
  have hhalt : (listScan P input output [] copy frames).runFrom
      (listCfg P (some .emit) input output
        ((encodeValues xs).reverse.reverse ++ env) rest [] copy [] frames) 1 =
      some (listCfg P none input output
        ((encodeValues xs).reverse.reverse ++ env) rest [] copy [] frames) :=
    ScanSystem.runFrom_one _ (listStep_emitNil P input output _ rest copy frames)
  have run := ScanSystem.runFrom_add _ hstart
    (ScanSystem.runFrom_add _ hscan
      (ScanSystem.runFrom_add _ hroot (ScanSystem.runFrom_add _ hemit hhalt)))
  rw [List.reverse_reverse] at run
  rw [listHalt_eq,
    show encodeV (.list xs) ++ rest =
      .listOpen :: (encodeValues xs ++ .close :: rest) by
        simp [encodeV, encodeValues],
    show 2 * (encodeValues xs).length + 3 =
      1 + ((encodeValues xs).length +
        (1 + ((encodeValues xs).reverse.length + 1))) by
        simp only [List.length_reverse]
        omega]
  exact run

end RegisterAutomata.PSpace.Lang.Runtime
