import RegisterAutomata.PSpace.Lang.Runtime.CoreSubsetPrimitiveDispatcher

namespace RegisterAutomata.PSpace.Lang.Runtime

open RegisterAutomata.PSpace.Machine

theorem coreSubset_enterLet_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (value : V) (tail env : List V)
    (input output : List Bool) (frames : List (Frame P))
    (hfetch : fetch P pc = .enterLet)
    (hnext : advance pc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env (value :: tail) frames)
      (enterLetTime env value + 1) =
    some (coreSubsetCfg P next input output (value :: env) tail
      (.letE env :: frames)) := by
  have hprog : coreMicroProg P pc = enterLetProg P := by
    simp [coreMicroProg, hfetch]
  have localRun : machineRun (coreMicroProg P pc)
      (vmBoundaryStacks P input output env (value :: tail) frames)
      (enterLetTime env value) =
      some (haltCfg (coreMicroProg P pc)
        (vmBoundaryStacks P input output (value :: env) tail
          (.letE env :: frames))) := by
    rw [hprog]
    exact enterLet_run P value tail env input output frames
  exact coreSubset_micro_run P pc next
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfetch))))) hnext
    input output env (value :: tail) frames (value :: env) tail
    (.letE env :: frames) (enterLetTime env value) localRun

theorem coreSubset_exitLet_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (current saved values : List V)
    (input output : List Bool) (frames : List (Frame P))
    (hfetch : fetch P pc = .exitLet)
    (hnext : advance pc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output current values (.letE saved :: frames))
      (restoreLetFrameTime current saved + 1) =
    some (coreSubsetCfg P next input output saved values frames) := by
  have hprog : coreMicroProg P pc = restoreLetFrameProg P := by
    simp [coreMicroProg, hfetch]
  have localRun : machineRun (coreMicroProg P pc)
      (vmBoundaryStacks P input output current values (.letE saved :: frames))
      (restoreLetFrameTime current saved) =
      some (haltCfg (coreMicroProg P pc)
        (vmBoundaryStacks P input output saved values frames)) := by
    rw [hprog]
    exact restoreLetFrame_run P current saved values input output frames
  exact coreSubset_micro_run P pc next
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hfetch))))) hnext
    input output current values (.letE saved :: frames) saved values frames
    (restoreLetFrameTime current saved) localRun

theorem coreSubset_push_enterLet_load0_exitLet_run
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pushPc enterPc loadPc exitPc next : PC P)
    (value : V) (tail env : List V) (frames : List (Frame P))
    (hpush : fetch P pushPc = .pushLit value)
    (hpushNext : advance pushPc 1 = some enterPc)
    (henter : fetch P enterPc = .enterLet)
    (henterNext : advance enterPc 1 = some loadPc)
    (hload : fetch P loadPc = .load 0)
    (hloadNext : advance loadPc 1 = some exitPc)
    (hexit : fetch P exitPc = .exitLet)
    (hexitNext : advance exitPc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pushPc [] [] env tail frames)
      (((encodeV value).length + 2) +
        (enterLetTime env value + 1) +
        (3 * (encodeV value).length + 3) +
        (restoreLetFrameTime (value :: env) env + 1)) =
    some (coreSubsetCfg P next [] [] env (value :: tail) frames) := by
  let pushTime := (encodeV value).length + 2
  let enterTime := enterLetTime env value + 1
  let loadTime := 3 * (encodeV value).length + 3
  let exitTime := restoreLetFrameTime (value :: env) env + 1
  have hp := coreSubset_pushLit_run P pushPc enterPc value [] [] env tail frames
    hpush hpushNext
  have he := coreSubset_enterLet_run P enterPc loadPc value tail env [] [] frames
    henter henterNext
  have hl := coreSubset_load_run P loadPc exitPc 0 [] value env tail
    (.letE env :: frames) hload rfl hloadNext
  have hx := coreSubset_exitLet_run P exitPc next (value :: env) env
    (value :: tail) [] [] frames hexit hexitNext
  rw [show pushTime + enterTime + loadTime + exitTime =
      pushTime + (enterTime + (loadTime + exitTime)) by omega,
    core_cfgRun_add]
  rw [hp]
  simp only [Option.bind_some]
  rw [core_cfgRun_add]
  rw [he]
  simp only [Option.bind_some]
  rw [core_cfgRun_add]
  have hl' : cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P loadPc [] [] (value :: env) tail
        (.letE env :: frames)) loadTime =
      some (coreSubsetCfg P exitPc [] [] (value :: env)
        (value :: tail) (.letE env :: frames)) := by
    simpa [loadTime, encodedValuesSize] using hl
  rw [hl']
  simpa [pushTime, enterTime, loadTime, exitTime] using hx

end RegisterAutomata.PSpace.Lang.Runtime
