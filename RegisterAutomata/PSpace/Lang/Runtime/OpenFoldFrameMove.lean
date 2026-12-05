import RegisterAutomata.PSpace.Lang.Runtime.OpenFoldFrameStages
import RegisterAutomata.PSpace.Lang.Runtime.BalancedScan

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

/-- The restore tape, given which scratch tape (`side`) is the sink `snk` and
the contents `other` of the remaining scratch tape. -/
def scratchRestoreOf (side : OpenFoldScratch) (snk other : List VTok) : List VTok :=
  match side with
  | .restore => snk
  | .copy => other

def scratchCopyOf (side : OpenFoldScratch) (snk other : List VTok) : List VTok :=
  match side with
  | .restore => other
  | .copy => snk

private def moveCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (side : OpenFoldScratch)
    (label : Option MoveValueScratchLabel) (input output : List Bool)
    (env src snk other : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (moveValueToScratchProg P side)).Cfg where
  l := label
  var := openFoldInit
  stk := openFoldStacks P input output env src (scratchRestoreOf side snk other)
    (scratchCopyOf side snk other) depth frames

private theorem moveStep_bit {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (side : OpenFoldScratch) (b : Bool)
    (input output : List Bool) (env src snk other : List VTok)
    (d : List Unit) (frames : List (FrameTok P)) :
    (compile (moveValueToScratchProg P side)).step
      (moveCfg P side (some .scan) input output env (.bit b :: src) snk other d
        frames) =
    some (moveCfg P side (some .scan) input output env src (.bit b :: snk) other
      d frames) := by
  cases side <;>
  simp [moveValueToScratchProg, moveCfg, openFoldStacks, openFoldInit,
    pushMoveScratch, scratchRestoreOf, scratchCopyOf, OpenFoldVar.isPayload,
    OpenFoldVar.isOpen, OpenFoldVar.isClose, OpenFoldVar.payload, compile,
    vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux] <;>
  congr 3 <;> funext key <;> cases key <;> rfl

private theorem moveStep_open {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (side : OpenFoldScratch) (tok : VTok)
    (htok : tok = .natOpen ∨ tok = .listOpen)
    (input output : List Bool) (env src snk other : List VTok)
    (d : List Unit) (frames : List (FrameTok P)) :
    (compile (moveValueToScratchProg P side)).step
      (moveCfg P side (some .scan) input output env (tok :: src) snk other d
        frames) =
    some (moveCfg P side (some .scan) input output env src (tok :: snk) other
      (() :: d) frames) := by
  rcases htok with rfl | rfl <;> cases side <;>
  simp [moveValueToScratchProg, moveCfg, openFoldStacks, openFoldInit,
    pushMoveScratch, scratchRestoreOf, scratchCopyOf, OpenFoldVar.isPayload,
    OpenFoldVar.isOpen, OpenFoldVar.isClose, OpenFoldVar.payload, compile,
    vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux] <;>
  congr 3 <;> funext key <;> cases key <;> rfl

private theorem moveStep_closeNested {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (side : OpenFoldScratch)
    (input output : List Bool) (env src snk other : List VTok)
    (d : List Unit) (frames : List (FrameTok P)) :
    (compile (moveValueToScratchProg P side)).step
      (moveCfg P side (some .scan) input output env (.close :: src) snk other
        (() :: () :: d) frames) =
    some (moveCfg P side (some .scan) input output env src (.close :: snk) other
      (() :: d) frames) := by
  cases side <;>
  simp [moveValueToScratchProg, moveCfg, openFoldStacks, openFoldInit,
    pushMoveScratch, scratchRestoreOf, scratchCopyOf, OpenFoldVar.isPayload,
    OpenFoldVar.isOpen, OpenFoldVar.isClose, OpenFoldVar.payload, compile,
    vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux] <;>
  congr 3 <;> funext key <;> cases key <;> rfl

private theorem moveStep_closeRoot {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (side : OpenFoldScratch)
    (input output : List Bool) (env src snk other : List VTok)
    (frames : List (FrameTok P)) :
    (compile (moveValueToScratchProg P side)).step
      (moveCfg P side (some .scan) input output env (.close :: src) snk other
        [()] frames) =
    some (moveCfg P side none input output env src (.close :: snk) other []
      frames) := by
  cases side <;>
  simp [moveValueToScratchProg, moveCfg, openFoldStacks, openFoldInit,
    pushMoveScratch, scratchRestoreOf, scratchCopyOf, OpenFoldVar.isPayload,
    OpenFoldVar.isOpen, OpenFoldVar.isClose, OpenFoldVar.payload, compile,
    vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux] <;>
  congr 3 <;> funext key <;> cases key <;> rfl

private def moveScan {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (side : OpenFoldScratch) (input output : List Bool)
    (env other : List VTok) (frames : List (FrameTok P)) :
    ScanSystem (compile (moveValueToScratchProg P side)).Cfg VTok id where
  step := (compile (moveValueToScratchProg P side)).step
  scanCfg src snk d :=
    moveCfg P side (some .scan) input output env src snk other d frames
  bit b src snk d := moveStep_bit P side b input output env src snk other d frames
  opn tok htok src snk d :=
    moveStep_open P side tok htok input output env src snk other d frames
  closeNested src snk d :=
    moveStep_closeNested P side input output env src snk other d frames

/-- Moving one balanced value from `values` onto a scratch tape reverses its
tokens there and takes exactly one step per token. -/
theorem moveValueToScratch_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (side : OpenFoldScratch) (value : V) (rest : List VTok)
    (input output : List Bool) (env snk other : List VTok)
    (frames : List (FrameTok P)) :
    machineRun (moveValueToScratchProg P side)
      (openFoldStacks P input output env (encodeV value ++ rest)
        (scratchRestoreOf side snk other) (scratchCopyOf side snk other) []
        frames)
      (encodeV value).length =
    some (haltCfg (moveValueToScratchProg P side)
      (openFoldStacks P input output env rest
        (scratchRestoreOf side ((encodeV value).reverse ++ snk) other)
        (scratchCopyOf side ((encodeV value).reverse ++ snk) other) [] frames)) := by
  have h := (moveScan P side input output env other frames).scanV_root
    (fun src snk => moveCfg P side none input output env src snk other [] frames)
    (fun src snk => moveStep_closeRoot P side input output env src snk other frames)
    value rest snk
  simp only [List.map_id] at h
  exact h

end RegisterAutomata.PSpace.Lang.Runtime
