import RegisterAutomata.PSpace.Lang.Runtime.StepSupported
import RegisterAutomata.PSpace.Lang.Runtime.Prologue
import RegisterAutomata.PSpace.Lang.Runtime.Epilogue
import RegisterAutomata.PSpace.Machine.SeqAny
import RegisterAutomata.PSpace.Lang.Runtime.SimulationTime
import RegisterAutomata.PSpace.Lang.Runtime.VMLayoutLift
import RegisterAutomata.PSpace.Machine.Wrappers

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

/-- The whole machine: encode the input, run the dispatcher, decode the result. -/
def wholeProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  (liftDataProg P prologue).seq
    ((coreSubsetDispatcher P).seq (liftDataProg P bitsEpilogue))

theorem bitsV_size_ge (x : List Bool) : x.length ≤ V.size (bitsV x) := by
  have h := valuesSize_ge_length
    (x.map fun b => (V.nat (if b then 1 else 0)))
  simp only [bitsV, size_list]
  simp only [List.length_map] at h
  omega

theorem initialBoundary {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (x : List Bool) :
    CanonicalBoundary P [] [] (initialState P x)
      (coreSubsetCfg P (entryPC P P.main) [] [] [bitsV x] [] []) :=
  CanonicalBoundary.live (entryPC P P.main) [] [bitsV x] []

/-- A halted canonical boundary has the shape of the top-return configuration. -/
theorem finalBoundary_shape {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {values env : List V}
    {c : (compile (coreSubsetDispatcher P)).Cfg}
    (h : CanonicalBoundary P [] []
      ({ pc := none, values := values, env := env, frames := [] } : State P) c) :
    c.l = none ∧ c.stk = vmBoundaryStacks P [] [] env values [] := by
  cases h with
  | topHalt r v e => exact ⟨rfl, rfl⟩

theorem macro_to_execAny {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {stk : Stacks (vmLayout P)}
    {cb : (compile (coreSubsetDispatcher P)).Cfg} {t peak : Nat}
    (hm : MacroRunWithin P (startCfg (coreSubsetDispatcher P) stk) cb t peak)
    (hcb : cb.l = none) :
    ExecAny (coreSubsetDispatcher P) stk cb.stk t peak := by
  obtain ⟨hrun, hpeak⟩ := hm
  rcases cb with ⟨l, v, s⟩
  simp only at hcb
  subst hcb
  refine ⟨⟨v, hrun⟩, ?_⟩
  intro u c hu
  by_cases hle : u ≤ t
  · exact hpeak u hle c hu
  · exfalso
    have hnone : machineRun (coreSubsetDispatcher P) stk (t + 1) = none := by
      rw [machineRun_succ]
      change (cfgRun (coreSubsetDispatcher P) _ t).bind _ = none
      rw [hrun]
      rfl
    have hge : t + 1 ≤ u := by omega
    have := machineRun_none_of_le (coreSubsetDispatcher P) stk hnone hge
    rw [hu] at this
    contradiction

/-! ### The exact abstract run and its macro-level lift -/

theorem finalState_size_le {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {x : List Bool} {y : List Bool} {t sp : Nat}
    (h : SourceEval P [] (mainCall P x) (bitsV y) t sp) :
    ∃ n, n ≤ 2 * t + 1 ∧
      StepsWithin (4 * (sp + 1)) n (initialState P x)
        ({ pc := none, values := [bitsV y], env := [bitsV x], frames := [] } :
          State P) := by
  obtain ⟨n1, hn1, hs1⟩ := h.mainCall_to_haltSteps_time
  obtain ⟨n2, hs2⟩ := h.mainCall_to_haltStepsWithin
  have heq : n1 = n2 := Steps.det_end rfl hs1 hs2.toSteps
  exact ⟨n2, by omega, hs2⟩

/-- The dispatcher alone: from the encoded input to the top-level return, with
time and peak space bounded linearly in `cap`. -/
theorem dispatcher_execAny {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (hP : AllowedProgram P) {x y : List Bool} {t sp : Nat}
    (h : SourceEval P [] (mainCall P x) (bitsV y) t sp) :
    ∃ Td, Td ≤ 2000 * (4 * (sp + 1)) * (2 * t + 1) ∧
      ExecAny (coreSubsetDispatcher P)
        (vmBoundaryStacks P [] [] [bitsV x] [] [])
        (vmBoundaryStacks P [] [] [bitsV x] [bitsV y] []) Td
        (6 * (4 * (sp + 1)) +
          2000 * (4 * (sp + 1)) * (coreSubsetDispatcher P).pushBound) := by
  obtain ⟨n, hn, hwithin⟩ := finalState_size_le h
  obtain ⟨Td, hrun, hTd⟩ := hwithin.toSupportedRun hP
  obtain ⟨cb, hcb, hm⟩ := hrun.lift _ (initialBoundary P x)
  obtain ⟨hl, hstk⟩ := finalBoundary_shape hcb
  have hstart : startCfg (coreSubsetDispatcher P)
      (vmBoundaryStacks P [] [] [bitsV x] [] []) =
      coreSubsetCfg P (entryPC P P.main) [] [] [bitsV x] [] [] := rfl
  rw [← hstart] at hm
  have hany := macro_to_execAny hm hl
  rw [hstk] at hany
  refine ⟨Td, ?_, hany⟩
  calc Td ≤ 2000 * (4 * (sp + 1)) * n := hTd
    _ ≤ 2000 * (4 * (sp + 1)) * (2 * t + 1) := Nat.mul_le_mul_left _ hn

theorem embed_initStacks {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (x : List Bool) :
    embedDataStacks P (initStacks dataLayout (Equiv.refl Bool) x) [] =
      initStacks (vmLayout P) (Equiv.refl Bool) x := by
  funext key
  cases key <;> rfl

theorem embed_finalStacks {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (y : List Bool) :
    embedDataStacks P (finalStacks dataLayout (Equiv.refl Bool) y) [] =
      finalStacks (vmLayout P) (Equiv.refl Bool) y := by
  funext key
  cases key <;> rfl

/-- The whole machine computes the source value with space linear in the source
space and time bounded by the source time times a linear factor. -/
theorem whole_exec {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (hP : AllowedProgram P) {x y : List Bool} {t sp : Nat}
    (h : SourceEval P [] (mainCall P x) (bitsV y) t sp) :
    ∃ T S,
      Exec (wholeProg P) (initStacks (vmLayout P) (Equiv.refl Bool) x)
        (finalStacks (vmLayout P) (Equiv.refl Bool) y) T S ∧
      S ≤ 5 * x.length + 2 +
        (6 + 2000 * (coreSubsetDispatcher P).pushBound) * (4 * (sp + 1)) ∧
      T ≤ 2 * x.length + 2 + 2000 * (4 * (sp + 1)) * (2 * t + 1) +
        7 * (4 * (sp + 1)) + 4 := by
  obtain ⟨Td, hTd, hany⟩ := dispatcher_execAny hP h
  obtain ⟨n, hn, hwithin⟩ := finalState_size_le h
  obtain ⟨Tr, hrun, _⟩ := hwithin.toSupportedRun hP
  have hfinal := hrun.end_size
  have hstart := hrun.start_size
  -- prologue
  have hpro := liftDataProg_exec P (prologue_exec x) (frames := [])
  rw [embed_initStacks] at hpro
  have hboundary : embedDataStacks P (dataStacks [] [] [bitsV x] [] [] [] 0) [] =
      vmBoundaryStacks P [] [] [bitsV x] [] [] := by
    have := core_embed_boundary P [] [] [bitsV x] [] ([] : List (Frame P))
    simpa [encodeFrames] using this
  rw [hboundary] at hpro
  -- epilogue
  have hepi := liftDataProg_exec P (bitsEpilogue_exec_general [bitsV x] y)
    (frames := [])
  rw [embed_finalStacks] at hepi
  have hboundary2 : embedDataStacks P (dataStacks [] [] [bitsV x] [bitsV y] [] [] 0) [] =
      vmBoundaryStacks P [] [] [bitsV x] [bitsV y] [] := by
    have := core_embed_boundary P [] [] [bitsV x] [bitsV y] ([] : List (Frame P))
    simpa [encodeFrames] using this
  rw [hboundary2] at hepi
  have hcomb := Exec.seq hpro (ExecAny.seq hany hepi)
  refine ⟨_, _, hcomb, ?_, ?_⟩
  · -- space
    have htot : total dataLayout (dataStacks [] [] [bitsV x] [bitsV y] [] [] 0) ≤
        6 * (4 * (sp + 1)) := by
      have h1 := vmBoundaryStacks_total_eq_data P [] [] [bitsV x] [bitsV y]
        ([] : List (Frame P))
      have h2 := vmBoundaryStacks_total_le_logicalSize P [] []
        ({ pc := none, values := [bitsV y], env := [bitsV x], frames := [] } :
          State P)
      simp only [encodedFramesSize, List.map_nil, List.sum_nil, Nat.add_zero] at h1
      simp only [List.length_nil] at h2
      have h3 : ({ pc := none, values := [bitsV y], env := [bitsV x], frames := [] } :
          State P).logicalSize ≤ 4 * (sp + 1) := hfinal
      omega
    have hpb : 6 * (4 * (sp + 1)) ≤
        (6 + 2000 * (coreSubsetDispatcher P).pushBound) * (4 * (sp + 1)) := by
      nlinarith [Nat.zero_le (2000 * (coreSubsetDispatcher P).pushBound * (4 * (sp + 1)))]
    have hpb2 : 6 * (4 * (sp + 1)) +
        2000 * (4 * (sp + 1)) * (coreSubsetDispatcher P).pushBound =
        (6 + 2000 * (coreSubsetDispatcher P).pushBound) * (4 * (sp + 1)) := by
      ring
    simp only [List.length_nil, Nat.add_zero]
    refine max_le (by omega) (max_le (by omega) (by omega))
  · -- time
    have hy : y.length ≤ 4 * (sp + 1) := by
      have h1 := bitsV_size_ge y
      have h3 : ({ pc := none, values := [bitsV y], env := [bitsV x], frames := [] } :
          State P).logicalSize ≤ 4 * (sp + 1) := hfinal
      simp only [State.logicalSize, valuesSize_cons, valuesSize_nil, framesSize_nil] at h3
      omega
    have henc : (encodeValues [bitsV x]).length ≤ 5 * (4 * (sp + 1)) := by
      have h1 := encodedValuesSize_le_valuesSize [bitsV x]
      have h3 : (initialState P x).logicalSize ≤ 4 * (sp + 1) := hstart
      simp only [initialState, State.logicalSize, frameSize, valuesSize_cons,
        valuesSize_nil, List.length_cons, List.length_nil, framesSize_nil] at h3
      rw [encodeValues_length]
      simp only [valuesSize_cons, valuesSize_nil] at h1
      omega
    omega

end RegisterAutomata.PSpace.Lang.Runtime
