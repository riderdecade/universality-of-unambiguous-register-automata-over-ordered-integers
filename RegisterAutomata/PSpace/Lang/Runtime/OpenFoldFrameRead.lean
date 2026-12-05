import RegisterAutomata.PSpace.Lang.Runtime.OpenFoldFrameMove

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

private def readCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (side : OpenFoldScratch) (label : Option FrameValueReadLabel)
    (input output : List Bool) (env values snk other : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) :
    (compile (frameValueToValuesProg P side)).Cfg where
  l := label
  var := openFoldInit
  stk := openFoldStacks P input output env values (scratchRestoreOf side snk other)
    (scratchCopyOf side snk other) depth frames

macro "read_step_simp" : tactic =>
  `(tactic| (simp [frameValueToValuesProg, readCfg, openFoldStacks, openFoldInit,
    pushScratch, peekScratch, popScratch, scratchRestoreOf, scratchCopyOf,
    classifyOpenFoldTok, payloadFrameTok, OpenFoldVar.isPayload,
    OpenFoldVar.isOpen, OpenFoldVar.isClose, OpenFoldVar.payload, compile,
    vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]))

private theorem readStep_bit {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (side : OpenFoldScratch) (b : Bool)
    (input output : List Bool) (env values snk other : List VTok) (d : List Unit)
    (frames : List (FrameTok P)) :
    (compile (frameValueToValuesProg P side)).step
      (readCfg P side (some .scan) input output env values snk other d
        (payloadFrameTok (.bit b) :: frames)) =
    some (readCfg P side (some .scan) input output env values (.bit b :: snk)
      other d frames) := by
  cases side <;> read_step_simp <;>
  congr 3 <;> funext key <;> cases key <;> rfl

private theorem readStep_open {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (side : OpenFoldScratch) (tok : VTok)
    (htok : tok = .natOpen ∨ tok = .listOpen)
    (input output : List Bool) (env values snk other : List VTok) (d : List Unit)
    (frames : List (FrameTok P)) :
    (compile (frameValueToValuesProg P side)).step
      (readCfg P side (some .scan) input output env values snk other d
        (payloadFrameTok tok :: frames)) =
    some (readCfg P side (some .scan) input output env values (tok :: snk)
      other (() :: d) frames) := by
  rcases htok with rfl | rfl <;> cases side <;> read_step_simp <;>
  congr 3 <;> funext key <;> cases key <;> rfl

private theorem readStep_closeNested {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (side : OpenFoldScratch)
    (input output : List Bool) (env values snk other : List VTok) (d : List Unit)
    (frames : List (FrameTok P)) :
    (compile (frameValueToValuesProg P side)).step
      (readCfg P side (some .scan) input output env values snk other
        (() :: () :: d) (payloadFrameTok .close :: frames)) =
    some (readCfg P side (some .scan) input output env values (.close :: snk)
      other (() :: d) frames) := by
  cases side <;> read_step_simp <;>
  congr 3 <;> funext key <;> cases key <;> rfl

private theorem readStep_closeRoot {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (side : OpenFoldScratch)
    (input output : List Bool) (env values snk other : List VTok)
    (frames : List (FrameTok P)) :
    (compile (frameValueToValuesProg P side)).step
      (readCfg P side (some .scan) input output env values snk other [()]
        (payloadFrameTok .close :: frames)) =
    some (readCfg P side (some .emit) input output env values (.close :: snk)
      other [] frames) := by
  cases side <;> read_step_simp <;>
  congr 3 <;> funext key <;> cases key <;> rfl

private theorem readStep_emitCons {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (side : OpenFoldScratch) (tok : VTok)
    (input output : List Bool) (env values snk other : List VTok)
    (frames : List (FrameTok P)) :
    (compile (frameValueToValuesProg P side)).step
      (readCfg P side (some .emit) input output env values (tok :: snk) other []
        frames) =
    some (readCfg P side (some .emit) input output env (tok :: values) snk other
      [] frames) := by
  cases side <;> read_step_simp <;>
  congr 3 <;> funext key <;> cases key <;> rfl

private theorem readStep_emitNil {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (side : OpenFoldScratch)
    (input output : List Bool) (env values other : List VTok)
    (frames : List (FrameTok P)) :
    (compile (frameValueToValuesProg P side)).step
      (readCfg P side (some .emit) input output env values [] other [] frames) =
    some (readCfg P side none input output env values [] other [] frames) := by
  cases side <;> read_step_simp <;> rfl

private def readScan {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (side : OpenFoldScratch) (input output : List Bool)
    (env values other : List VTok) :
    ScanSystem (compile (frameValueToValuesProg P side)).Cfg (FrameTok P)
      payloadFrameTok where
  step := (compile (frameValueToValuesProg P side)).step
  scanCfg src snk d :=
    readCfg P side (some .scan) input output env values snk other d src
  bit b src snk d := readStep_bit P side b input output env values snk other d src
  opn tok htok src snk d :=
    readStep_open P side tok htok input output env values snk other d src
  closeNested src snk d :=
    readStep_closeNested P side input output env values snk other d src

private theorem readEmit_loop {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (side : OpenFoldScratch) (toks : List VTok)
    (input output : List Bool) (env values other : List VTok)
    (frames : List (FrameTok P)) :
    (readScan P side input output env [] other).runFrom
      (readCfg P side (some .emit) input output env values toks other []
        frames) toks.length =
    some (readCfg P side (some .emit) input output env (toks.reverse ++ values)
      [] other [] frames) := by
  induction toks generalizing values with
  | nil => simp [ScanSystem.runFrom]
  | cons tok toks ih =>
      simp only [List.length_cons]
      rw [show toks.length + 1 = 1 + toks.length by omega]
      apply ScanSystem.runFrom_add
      · exact ScanSystem.runFrom_one _
          (readStep_emitCons P side tok input output env values toks other frames)
      · simpa [List.reverse_cons, List.append_assoc] using ih (tok :: values)

/-- Reading one balanced value from the frame tape through a scratch tape
leaves it on `values` in its original order, in `2 * |encodeV value| + 1`
steps. -/
theorem frameValueToValues_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (side : OpenFoldScratch) (value : V)
    (rest : List (FrameTok P)) (input output : List Bool)
    (env values other : List VTok) :
    machineRun (frameValueToValuesProg P side)
      (openFoldStacks P input output env values
        (scratchRestoreOf side [] other) (scratchCopyOf side [] other) []
        ((encodeV value).map payloadFrameTok ++ rest))
      (2 * (encodeV value).length + 1) =
    some (haltCfg (frameValueToValuesProg P side)
      (openFoldStacks P input output env (encodeV value ++ values)
        (scratchRestoreOf side [] other) (scratchCopyOf side [] other) []
        rest)) := by
  have hscan : (readScan P side input output env [] other).runFrom
      (readCfg P side (some .scan) input output env values [] other []
        ((encodeV value).map payloadFrameTok ++ rest)) (encodeV value).length =
      some (readCfg P side (some .emit) input output env values
        ((encodeV value).reverse ++ []) other [] rest) :=
    (readScan P side input output env values other).scanV_root
      (fun src snk =>
        readCfg P side (some .emit) input output env values snk other [] src)
      (fun src snk =>
        readStep_closeRoot P side input output env values snk other src)
      value rest []
  rw [List.append_nil] at hscan
  have hemit := readEmit_loop P side (encodeV value).reverse input output env
    values other rest
  rw [List.reverse_reverse, List.length_reverse] at hemit
  have hhalt : (readScan P side input output env [] other).runFrom
      (readCfg P side (some .emit) input output env (encodeV value ++ values) []
        other [] rest) 1 =
      some (readCfg P side none input output env (encodeV value ++ values) []
        other [] rest) :=
    ScanSystem.runFrom_one _ (readStep_emitNil P side input output env
      (encodeV value ++ values) other rest)
  have run := ScanSystem.runFrom_add _ hscan (ScanSystem.runFrom_add _ hemit hhalt)
  rw [show 2 * (encodeV value).length + 1 =
    (encodeV value).length + ((encodeV value).length + 1) by omega]
  exact run

end RegisterAutomata.PSpace.Lang.Runtime
