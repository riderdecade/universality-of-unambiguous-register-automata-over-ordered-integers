import RegisterAutomata.PSpace.Lang.Runtime.ListOps
import RegisterAutomata.PSpace.Lang.Runtime.BalancedScan

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

/-! ### Discarding the rest of a list -/

inductive DiscardLabel
  | start | scan | fail
  deriving Fintype, DecidableEq

/-- Discard the remaining contents of the list being read and its closing
bracket, moving the discarded tokens onto the copy tape. -/
def discardRestProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := DiscardLabel
  Var := OpenFoldVar
  main := .start
  initial := openFoldInit
  code
    | .start =>
        .push .depth (fun _ => ())
          (.load (fun _ => openFoldInit) (.goto fun _ => .scan))
    | .scan => by
        let again : TM2.Stmt (vmLayout P).Γ DiscardLabel OpenFoldVar :=
          .load (fun _ => openFoldInit) (.goto fun _ => .scan)
        let close : TM2.Stmt (vmLayout P).Γ DiscardLabel OpenFoldVar :=
          .pop .depth (fun var _ => var)
            (.peek .depth (fun var top => ⟨var.tok, top.isSome⟩)
              (.branch (fun var => var.present)
                (.push .copy (fun _ => .close) again)
                (.load (fun _ => openFoldInit) .halt)))
        let after : TM2.Stmt (vmLayout P).Γ DiscardLabel OpenFoldVar :=
          .branch OpenFoldVar.isOpen
            (.push .copy OpenFoldVar.payload
              (.push .depth (fun _ => ()) again))
            (.branch OpenFoldVar.isClose close
              (.push .copy OpenFoldVar.payload again))
        exact .peek .values (fun _ tok =>
          ⟨match tok with | some value => .payload value | none => .none,
            tok.isSome⟩)
          (.branch OpenFoldVar.isPayload
            (.pop .values (fun var _ => var) after)
            (openFoldFail .fail))
    | .fail => .goto fun _ => .fail

private def dsCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (label : Option DiscardLabel) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) : (compile (discardRestProg P)).Cfg where
  l := label
  var := openFoldInit
  stk := openFoldStacks P input output env values restore copy depth frames

macro "ds_step_simp" : tactic =>
  `(tactic| (simp [discardRestProg, dsCfg, openFoldStacks, openFoldInit,
    OpenFoldVar.isPayload, OpenFoldVar.isOpen, OpenFoldVar.isClose,
    OpenFoldVar.payload, compile, vmLayout, VMKey.Alphabet, Turing.TM2.step,
    Turing.TM2.stepAux]))

private theorem dsStep_start {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env values restore copy : List VTok) (frames : List (FrameTok P)) :
    (compile (discardRestProg P)).step
      (dsCfg P (some .start) input output env values restore copy [] frames) =
    some (dsCfg P (some .scan) input output env values restore copy [()] frames) := by
  ds_step_simp <;>
  congr 3 <;> funext key <;> cases key <;> rfl

private theorem dsStep_bit {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (b : Bool) (input output : List Bool)
    (env values restore copy : List VTok) (d : List Unit)
    (frames : List (FrameTok P)) :
    (compile (discardRestProg P)).step
      (dsCfg P (some .scan) input output env (.bit b :: values) restore copy d
        frames) =
    some (dsCfg P (some .scan) input output env values restore (.bit b :: copy) d
      frames) := by
  ds_step_simp <;>
  congr 3 <;> funext key <;> cases key <;> rfl

private theorem dsStep_open {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (tok : VTok) (htok : tok = .natOpen ∨ tok = .listOpen)
    (input output : List Bool) (env values restore copy : List VTok)
    (d : List Unit) (frames : List (FrameTok P)) :
    (compile (discardRestProg P)).step
      (dsCfg P (some .scan) input output env (tok :: values) restore copy d
        frames) =
    some (dsCfg P (some .scan) input output env values restore (tok :: copy)
      (() :: d) frames) := by
  rcases htok with rfl | rfl <;> ds_step_simp <;>
  congr 3 <;> funext key <;> cases key <;> rfl

private theorem dsStep_closeNested {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env values restore copy : List VTok) (d : List Unit)
    (frames : List (FrameTok P)) :
    (compile (discardRestProg P)).step
      (dsCfg P (some .scan) input output env (.close :: values) restore copy
        (() :: () :: d) frames) =
    some (dsCfg P (some .scan) input output env values restore (.close :: copy)
      (() :: d) frames) := by
  ds_step_simp <;>
  congr 3 <;> funext key <;> cases key <;> rfl

private theorem dsStep_closeRoot {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env values restore copy : List VTok) (frames : List (FrameTok P)) :
    (compile (discardRestProg P)).step
      (dsCfg P (some .scan) input output env (.close :: values) restore copy
        [()] frames) =
    some (dsCfg P none input output env values restore copy [] frames) := by
  ds_step_simp <;>
  congr 3 <;> funext key <;> cases key <;> rfl

private def dsScan {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env restore : List VTok)
    (frames : List (FrameTok P)) :
    ScanSystem (compile (discardRestProg P)).Cfg VTok id where
  step := (compile (discardRestProg P)).step
  scanCfg src snk d :=
    dsCfg P (some .scan) input output env src restore snk d frames
  bit b src snk d := dsStep_bit P b input output env src restore snk d frames
  opn tok htok src snk d :=
    dsStep_open P tok htok input output env src restore snk d frames
  closeNested src snk d :=
    dsStep_closeNested P input output env src restore snk d frames

private theorem dsHalt_eq {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    haltCfg (discardRestProg P)
      (openFoldStacks P input output env values restore copy depth frames) =
    dsCfg P none input output env values restore copy depth frames := rfl

/-- Discarding the remaining contents of a list and its closing bracket takes
`|contents| + 2` steps. -/
theorem discardRest_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (xs : List V) (rest : List VTok) (input output : List Bool)
    (env restore copy : List VTok) (frames : List (FrameTok P)) :
    machineRun (discardRestProg P)
      (openFoldStacks P input output env (encodeValues xs ++ .close :: rest)
        restore copy [] frames)
      ((encodeValues xs).length + 2) =
    some (haltCfg (discardRestProg P)
      (openFoldStacks P input output env rest restore
        ((encodeValues xs).reverse ++ copy) [] frames)) := by
  have hstart : (dsScan P input output [] restore frames).runFrom
      (dsCfg P (some .start) input output env
        (encodeValues xs ++ .close :: rest) restore copy [] frames) 1 =
      some (dsCfg P (some .scan) input output env
        (encodeValues xs ++ .close :: rest) restore copy [()] frames) :=
    ScanSystem.runFrom_one _ (dsStep_start P input output env _ restore copy frames)
  have hscan : (dsScan P input output [] restore frames).runFrom
      (dsCfg P (some .scan) input output env
        (encodeValues xs ++ .close :: rest) restore copy [()] frames)
      (encodeValues xs).length =
      some (dsCfg P (some .scan) input output env (.close :: rest) restore
        ((encodeValues xs).reverse ++ copy) [()] frames) := by
    have h := ScanSystem.scanValues_nested
      (dsScan P input output env restore frames) xs (.close :: rest) copy []
    simp only [List.map_id] at h
    exact h
  have hroot : (dsScan P input output [] restore frames).runFrom
      (dsCfg P (some .scan) input output env (.close :: rest) restore
        ((encodeValues xs).reverse ++ copy) [()] frames) 1 =
      some (dsCfg P none input output env rest restore
        ((encodeValues xs).reverse ++ copy) [] frames) :=
    ScanSystem.runFrom_one _ (dsStep_closeRoot P input output env rest restore _
      frames)
  have run := ScanSystem.runFrom_add _ hstart
    (ScanSystem.runFrom_add _ hscan hroot)
  rw [dsHalt_eq, show (encodeValues xs).length + 2 =
    1 + ((encodeValues xs).length + 1) by omega]
  exact run

/-! ### `head` -/

def applyHeadProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  (dropValuesTokProg P).seq
    ((moveValueToScratchProg P .restore).seq
      ((discardRestProg P).seq
        ((clearCopyProg P).seq (emitScratchProg P .restore))))

def applyHeadTime (a : V) (xs : List V) : Nat :=
  1 + ((encodeV a).length +
    (((encodeValues xs).length + 2) +
      (((encodeValues xs).reverse.length + 1) + ((encodeV a).reverse.length + 1))))

theorem applyHead_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (a : V) (xs rest env : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (applyHeadProg P)
      (vmBoundaryStacks P input output env (.list (a :: xs) :: rest) frames)
      (applyHeadTime a xs) =
    some (haltCfg (applyHeadProg P)
      (vmBoundaryStacks P input output env (a :: rest) frames)) := by
  have g0 : encodeValues (.list (a :: xs) :: rest) =
      .listOpen :: (encodeV a ++ (encodeValues xs ++ .close :: encodeValues rest)) := by
    simp [encodeV, encodeValues, List.append_assoc]
  have h1 := dropValuesTok_run P .listOpen input output (encodeValues env)
    (encodeV a ++ (encodeValues xs ++ .close :: encodeValues rest)) [] []
    [] (encodeFrames P frames)
  have h2 := moveValueToScratch_run P .restore a
    (encodeValues xs ++ .close :: encodeValues rest) input output
    (encodeValues env) [] [] (encodeFrames P frames)
  simp only [scratchRestoreOf, scratchCopyOf, List.append_nil] at h2
  have h3 := discardRest_run P xs (encodeValues rest) input output
    (encodeValues env) (encodeV a).reverse [] (encodeFrames P frames)
  rw [List.append_nil] at h3
  have h4 := clearCopy_run P (encodeValues xs).reverse input output
    (encodeValues env) (encodeValues rest) (encodeV a).reverse []
    (encodeFrames P frames)
  have h5 := emitScratchRestore_run P (encodeV a).reverse input output
    (encodeValues env) (encodeValues rest) [] [] (encodeFrames P frames)
  rw [List.reverse_reverse] at h5
  have hchain := machineRun_seq _ _ _ _ _ h1 (machineRun_seq _ _ _ _ _ h2
    (machineRun_seq _ _ _ _ _ h3 (machineRun_seq _ _ _ _ _ h4 h5)))
  rw [vmBoundary_eq_openFold, vmBoundary_eq_openFold, g0]
  exact hchain

end RegisterAutomata.PSpace.Lang.Runtime
