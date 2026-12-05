import RegisterAutomata.PSpace.Lang.Runtime.SimulationCorrect

namespace RegisterAutomata.PSpace.Lang

open Runtime

theorem SourceEval.mainBody_to_haltSteps {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {x : List Bool} {v : V} {t sp : ℕ}
    (h : SourceEval P [bitsV x] (P.body P.main) v t sp) :
    ∃ n, Steps n (initialState P x)
      { pc := none, values := [v], env := [bitsV x], frames := [] } := by
  obtain ⟨n, hbody⟩ := h.toSteps (base := []) (frames := []) (bodySlice P P.main)
  have hbody' : Steps n (initialState P x)
      { pc := some (bodySlice P P.main).exitPC,
        values := [v], env := [bitsV x], frames := [] } := by
    simpa [initialState, bodySlice_start_eq_entryPC] using hbody
  have hret : Steps 1
      { pc := some (bodySlice P P.main).exitPC,
        values := [v], env := [bitsV x], frames := [] }
      { pc := none, values := [v], env := [bitsV x], frames := [] } := by
    apply Steps.one
    simp [step, bodySlice_exit_fetch_ret]
  exact ⟨_, Steps.trans hbody' hret⟩

theorem SourceEval.mainBody_to_runN_halted {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {x : List Bool} {v : V} {t sp : ℕ}
    (h : SourceEval P [bitsV x] (P.body P.main) v t sp) :
    ∃ n s, runN n (initialState P x) = some s ∧ haltedWith s v := by
  obtain ⟨n, hsteps⟩ := h.mainBody_to_haltSteps
  let halted : State P :=
    { pc := none, values := [v], env := [bitsV x], frames := [] }
  refine ⟨n, halted, (runN_eq_some_iff_steps n (initialState P x) halted).2 ?_, ?_⟩
  · simpa [halted] using hsteps
  · simp [halted, haltedWith]

theorem SourceEval.mainCall_body {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {x : List Bool} {v : V} {t sp : ℕ}
    (h : SourceEval P [] (mainCall P x) v t sp) :
    P.arity P.main = 1 ∧
      ∃ tb sb, SourceEval P [bitsV x] (P.body P.main) v tb sb := by
  have hcall : SourceEval P [] (.call P.main [.lit (bitsV x)]) v t sp := by
    simpa [mainCall] using h
  cases hcall with
  | call hargs harity hbody =>
      cases hargs with
      | cons head tail =>
          cases head
          cases tail
          exact ⟨by simpa using harity.symm, ⟨_, _, hbody⟩⟩

theorem SourceEval.mainCall_to_runN_halted {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {x : List Bool} {v : V} {t sp : ℕ}
    (h : SourceEval P [] (mainCall P x) v t sp) :
    ∃ n s, runN n (initialState P x) = some s ∧ haltedWith s v := by
  obtain ⟨_, tb, sb, hbody⟩ := h.mainCall_body
  exact hbody.mainBody_to_runN_halted

end RegisterAutomata.PSpace.Lang
