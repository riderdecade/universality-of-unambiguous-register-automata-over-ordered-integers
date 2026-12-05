import RegisterAutomata.PSpace.Machine.Compile

namespace RegisterAutomata.PSpace.Machine

open Turing

/-- Initial machine configuration with an arbitrary family of stacks. -/
def startCfg {L : Layout} (P : Prog L) (s : Stacks L) : (compile P).Cfg where
  l := some P.main
  var := P.initial
  stk := s

/-- Canonical halted configuration with the program's initial local state. -/
def haltCfg {L : Layout} (P : Prog L) (s : Stacks L) : (compile P).Cfg where
  l := none
  var := P.initial
  stk := s

/-- Partial run from an arbitrary stack family. -/
def machineRun {L : Layout} (P : Prog L) (s : Stacks L) (t : ℕ) :
    Option (compile P).Cfg :=
  (fun o => o.bind (compile P).step)^[t] (some (startCfg P s))

@[simp]
theorem machineRun_zero {L : Layout} (P : Prog L) (s : Stacks L) :
    machineRun P s 0 = some (startCfg P s) := rfl

theorem machineRun_succ {L : Layout} (P : Prog L) (s : Stacks L) (t : ℕ) :
    machineRun P s (t + 1) = (machineRun P s t).bind (compile P).step := by
  rw [show t + 1 = t.succ by omega]
  exact Function.iterate_succ_apply' _ _ _

theorem machineRun_none_of_le {L : Layout} (P : Prog L) (s : Stacks L)
    {t u : ℕ} (halted : machineRun P s t = none) (htu : t ≤ u) :
    machineRun P s u = none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htu
  clear htu
  induction d with
  | zero => simpa using halted
  | succ d ih =>
      rw [Nat.add_succ, machineRun_succ, ih]
      rfl

/-- Big-step execution: exact halt time plus a uniform bound for every live configuration. -/
def Exec {L : Layout} (P : Prog L) (s s' : Stacks L) (t sp : ℕ) : Prop :=
  machineRun P s t = some (haltCfg P s') ∧
    ∀ u c, machineRun P s u = some c → total L c.stk ≤ sp

theorem Exec.start_space {L : Layout} {P : Prog L} {s s' : Stacks L} {t sp : ℕ}
    (h : Exec P s s' t sp) : total L s ≤ sp := by
  exact h.2 0 (startCfg P s) rfl

theorem Exec.finish_space {L : Layout} {P : Prog L} {s s' : Stacks L} {t sp : ℕ}
    (h : Exec P s s' t sp) : total L s' ≤ sp := by
  exact h.2 t (haltCfg P s') h.1

theorem Exec.halted_next {L : Layout} {P : Prog L} {s s' : Stacks L} {t sp : ℕ}
    (h : Exec P s s' t sp) : machineRun P s (t + 1) = none := by
  rw [machineRun_succ, h.1]
  rfl

theorem Exec.output_deterministic {L : Layout} {P : Prog L} {s s₁ s₂ : Stacks L}
    {t₁ t₂ sp₁ sp₂ : ℕ} (h₁ : Exec P s s₁ t₁ sp₁) (h₂ : Exec P s s₂ t₂ sp₂) :
    s₁ = s₂ := by
  rcases Nat.le_total t₁ t₂ with hle | hle
  · rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · have hc : haltCfg P s₁ = haltCfg P s₂ := Option.some.inj (h₁.1.symm.trans h₂.1)
      funext k
      exact congrArg (fun c => c.stk k) hc
    · have hnone := machineRun_none_of_le P s h₁.halted_next (by omega : t₁ + 1 ≤ t₂)
      rw [h₂.1] at hnone
      contradiction
  · rcases Nat.eq_or_lt_of_le hle with hEq | hlt
    · subst t₁
      have hc : haltCfg P s₁ = haltCfg P s₂ := Option.some.inj (h₁.1.symm.trans h₂.1)
      funext k
      exact congrArg (fun c => c.stk k) hc
    · have hnone := machineRun_none_of_le P s h₂.halted_next (by omega : t₂ + 1 ≤ t₁)
      rw [h₁.1] at hnone
      contradiction

end RegisterAutomata.PSpace.Machine
