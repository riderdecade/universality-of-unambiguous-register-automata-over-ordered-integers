import RegisterAutomata.PSpace.Lang.Runtime.OpenFoldFrameMove

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

private def savedCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (label : Option SavedToRestoreLabel)
    (input output : List Bool) (env values snk copy : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) :
    (compile (savedToRestoreProg P)).Cfg where
  l := label
  var := openFoldInit
  stk := openFoldStacks P input output env values snk copy depth frames

macro "saved_step_simp" : tactic =>
  `(tactic| (simp [savedToRestoreProg, savedCfg, openFoldStacks, openFoldInit,
    classifyOpenFoldTok, payloadFrameTok, OpenFoldVar.isListOpen,
    OpenFoldVar.isPayload, OpenFoldVar.isOpen, OpenFoldVar.isClose,
    OpenFoldVar.payload, compile, vmLayout, VMKey.Alphabet, Turing.TM2.step,
    Turing.TM2.stepAux]))

private theorem savedStep_listOpen {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env values snk copy : List VTok) (frames : List (FrameTok P)) :
    (compile (savedToRestoreProg P)).step
      (savedCfg P (some .open) input output env values snk copy []
        (payloadFrameTok .listOpen :: frames)) =
    some (savedCfg P (some .scan) input output env values (.listOpen :: snk)
      copy [()] frames) := by
  saved_step_simp <;>
  congr 3 <;> funext key <;> cases key <;> rfl

private theorem savedStep_bit {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (b : Bool) (input output : List Bool)
    (env values snk copy : List VTok) (d : List Unit)
    (frames : List (FrameTok P)) :
    (compile (savedToRestoreProg P)).step
      (savedCfg P (some .scan) input output env values snk copy d
        (payloadFrameTok (.bit b) :: frames)) =
    some (savedCfg P (some .scan) input output env values (.bit b :: snk) copy
      d frames) := by
  saved_step_simp <;>
  congr 3 <;> funext key <;> cases key <;> rfl

private theorem savedStep_open {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (tok : VTok) (htok : tok = .natOpen ∨ tok = .listOpen)
    (input output : List Bool) (env values snk copy : List VTok) (d : List Unit)
    (frames : List (FrameTok P)) :
    (compile (savedToRestoreProg P)).step
      (savedCfg P (some .scan) input output env values snk copy d
        (payloadFrameTok tok :: frames)) =
    some (savedCfg P (some .scan) input output env values (tok :: snk) copy
      (() :: d) frames) := by
  rcases htok with rfl | rfl <;> saved_step_simp <;>
  congr 3 <;> funext key <;> cases key <;> rfl

private theorem savedStep_closeNested {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env values snk copy : List VTok) (d : List Unit)
    (frames : List (FrameTok P)) :
    (compile (savedToRestoreProg P)).step
      (savedCfg P (some .scan) input output env values snk copy
        (() :: () :: d) (payloadFrameTok .close :: frames)) =
    some (savedCfg P (some .scan) input output env values (.close :: snk) copy
      (() :: d) frames) := by
  saved_step_simp <;>
  congr 3 <;> funext key <;> cases key <;> rfl

private theorem savedStep_closeRoot {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env values snk copy : List VTok) (frames : List (FrameTok P)) :
    (compile (savedToRestoreProg P)).step
      (savedCfg P (some .scan) input output env values snk copy [()]
        (payloadFrameTok .close :: frames)) =
    some (savedCfg P none input output env values (.close :: snk) copy []
      frames) := by
  saved_step_simp <;>
  congr 3 <;> funext key <;> cases key <;> rfl

private def savedScan {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values copy : List VTok) :
    ScanSystem (compile (savedToRestoreProg P)).Cfg (FrameTok P)
      payloadFrameTok where
  step := (compile (savedToRestoreProg P)).step
  scanCfg src snk d := savedCfg P (some .scan) input output env values snk copy d src
  bit b src snk d := savedStep_bit P b input output env values snk copy d src
  opn tok htok src snk d :=
    savedStep_open P tok htok input output env values snk copy d src
  closeNested src snk d :=
    savedStep_closeNested P input output env values snk copy d src

private theorem savedHalt_eq {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env values snk copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    haltCfg (savedToRestoreProg P)
      (openFoldStacks P input output env values snk copy depth frames) =
    savedCfg P none input output env values snk copy depth frames := rfl

/-- The saved-environment list on the frame tape is moved, reversed, onto
`restore`, one step per token. -/
theorem savedToRestore_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (saved : List V) (rest : List (FrameTok P))
    (input output : List Bool) (env values snk copy : List VTok) :
    machineRun (savedToRestoreProg P)
      (openFoldStacks P input output env values snk copy []
        ((encodeV (.list saved)).map payloadFrameTok ++ rest))
      (encodeV (.list saved)).length =
    some (haltCfg (savedToRestoreProg P)
      (openFoldStacks P input output env values
        ((encodeV (.list saved)).reverse ++ snk) copy [] rest)) := by
  have hopen : (savedScan P input output env values copy).runFrom
      (savedCfg P (some .open) input output env values snk copy []
        (payloadFrameTok .listOpen ::
          ((saved.flatMap encodeV).map payloadFrameTok ++
            payloadFrameTok .close :: rest))) 1 =
      some (savedCfg P (some .scan) input output env values (.listOpen :: snk)
        copy [()]
        ((saved.flatMap encodeV).map payloadFrameTok ++
          payloadFrameTok .close :: rest)) :=
    ScanSystem.runFrom_one _ (savedStep_listOpen P input output env values snk
      copy _)
  have hvalues := ScanSystem.scanValues_nested
    (savedScan P input output env values copy) saved
    (payloadFrameTok .close :: rest) (.listOpen :: snk) []
  have hclose : (savedScan P input output env values copy).runFrom
      (savedCfg P (some .scan) input output env values
        ((saved.flatMap encodeV).reverse ++ .listOpen :: snk) copy [()]
        (payloadFrameTok .close :: rest)) 1 =
      some (savedCfg P none input output env values
        (.close :: ((saved.flatMap encodeV).reverse ++ .listOpen :: snk)) copy []
        rest) :=
    ScanSystem.runFrom_one _ (savedStep_closeRoot P input output env values
      ((saved.flatMap encodeV).reverse ++ .listOpen :: snk) copy rest)
  have run := ScanSystem.runFrom_add _ hopen
    (ScanSystem.runFrom_add _ hvalues hclose)
  have htime : 1 + ((saved.flatMap encodeV).length + 1) =
      (encodeV (.list saved)).length := by
    simp [encodeV]; omega
  rw [← htime]
  show (savedScan P input output env values copy).runFrom
      (savedCfg P (some .open) input output env values snk copy []
        ((encodeV (.list saved)).map payloadFrameTok ++ rest)) _ = _
  rw [savedHalt_eq]
  simpa [encodeV, savedCfg, List.reverse_append, List.append_assoc] using run

end RegisterAutomata.PSpace.Lang.Runtime
