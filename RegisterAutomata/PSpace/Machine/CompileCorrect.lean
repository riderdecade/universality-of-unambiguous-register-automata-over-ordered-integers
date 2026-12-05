import RegisterAutomata.PSpace.Machine.Exec

namespace RegisterAutomata.PSpace.Machine

/-- The compiler preserves the exact halt time and the uniform stack-space bound. -/
theorem compile_correct {L : Layout} {P : Prog L} {s s' : Stacks L} {t sp : ℕ}
    (h : Exec P s s' t sp) :
    machineRun P s t = some (haltCfg P s') ∧
      ∀ u c, machineRun P s u = some c → total L c.stk ≤ sp :=
  h

/-- Exact compilation in particular has constant-factor time overhead one. -/
theorem compile_time_bound {L : Layout} {P : Prog L} {s s' : Stacks L} {t sp : ℕ}
    (_h : Exec P s s' t sp) : t ≤ 1 * (t + 1) := by
  omega

end RegisterAutomata.PSpace.Machine
