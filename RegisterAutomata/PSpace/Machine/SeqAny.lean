import RegisterAutomata.PSpace.Machine.SeqK

/-!
# Sequencing after a program that halts with an arbitrary local variable

`Prog.seq` ignores the first program's final local variable, but `machineRun_seq`
asks for the canonical halted configuration.  This file proves the same
statements for a first program that halts in any configuration with no label.
-/

namespace RegisterAutomata.PSpace.Machine

open Turing

variable {L : Layout}

theorem embedLeft_halted_eq (P Q : Prog L) (c : (compile P).Cfg) (hc : c.l = none) :
    embedLeftCfg P Q c = embedRightCfg P Q (startCfg Q c.stk) := by
  rcases c with ⟨l, v, s⟩
  simp only at hc
  subst hc
  rfl

theorem machineRun_seq_right_any (P Q : Prog L) (s₀ : Stacks L) {tP n : ℕ}
    (c : (compile P).Cfg) (hc : c.l = none)
    (hP : machineRun P s₀ tP = some c) {cq : (compile Q).Cfg}
    (hQ : machineRun Q c.stk n = some cq) :
    machineRun (P.seq Q) s₀ (tP + n) = some (embedRightCfg P Q cq) := by
  rw [show tP + n = n + tP by omega, machineRun, Function.iterate_add_apply]
  have hleft := machineRun_seq_left P Q s₀ hP
  have hleft' : (fun o => o.bind (compile (P.seq Q)).step)^[tP]
      (some (startCfg (P.seq Q) s₀)) = some (embedLeftCfg P Q c) := hleft
  rw [hleft', embedLeft_halted_eq P Q c hc]
  exact iterate_lift (compile Q).step (compile (P.seq Q)).step
    (embedRightCfg P Q) (fun _ _ h => step_embedRight P Q h) n (startCfg Q c.stk)
    cq hQ

/-- `P` halts, with any local variable, at stacks `s₁`, within `sp` cells. -/
def ExecAny (P : Prog L) (s s₁ : Stacks L) (t sp : ℕ) : Prop :=
  (∃ v, machineRun P s t = some { l := none, var := v, stk := s₁ }) ∧
    ∀ u c, machineRun P s u = some c → total L c.stk ≤ sp

theorem Exec.toAny {P : Prog L} {s s₁ : Stacks L} {t sp : ℕ}
    (h : Exec P s s₁ t sp) : ExecAny P s s₁ t sp :=
  ⟨⟨P.initial, h.1⟩, h.2⟩

theorem ExecAny.seq {P Q : Prog L} {s₀ s₁ s₂ : Stacks L} {tP tQ spP spQ : ℕ}
    (hP : ExecAny P s₀ s₁ tP spP) (hQ : Exec Q s₁ s₂ tQ spQ) :
    Exec (P.seq Q) s₀ s₂ (tP + tQ) (max spP spQ) := by
  obtain ⟨⟨v, hrunP⟩, hspP⟩ := hP
  have hrun : machineRun (P.seq Q) s₀ (tP + tQ) = some (haltCfg (P.seq Q) s₂) := by
    have h := machineRun_seq_right_any P Q s₀ (c := { l := none, var := v, stk := s₁ })
      rfl hrunP (cq := haltCfg Q s₂) hQ.1
    exact h
  constructor
  · exact hrun
  · intro u c hu
    by_cases hleft : u ≤ tP
    · cases hp : machineRun P s₀ u with
      | none =>
          have hnone := machineRun_none_of_le P s₀ hp hleft
          rw [hrunP] at hnone
          contradiction
      | some cp =>
          have hs := machineRun_seq_left P Q s₀ hp
          rw [hu] at hs
          have hc : c = embedLeftCfg P Q cp := Option.some.inj hs
          subst c
          simpa using (hspP u cp hp).trans (Nat.le_max_left _ _)
    · have htPle : tP ≤ u := by omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htPle
      by_cases hright : d ≤ tQ
      · cases hq : machineRun Q s₁ d with
        | none =>
            have hnone := machineRun_none_of_le Q s₁ hq hright
            rw [hQ.1] at hnone
            contradiction
        | some cq =>
            have hs := machineRun_seq_right_any P Q s₀
              (c := { l := none, var := v, stk := s₁ }) rfl hrunP (cq := cq) hq
            rw [hu] at hs
            have hc : c = embedRightCfg P Q cq := Option.some.inj hs
            subst c
            simpa using (hQ.2 d cq hq).trans (Nat.le_max_right _ _)
      · have hnone0 : machineRun (P.seq Q) s₀ (tP + tQ + 1) = none := by
          rw [machineRun_succ, hrun]
          rfl
        have hd : tQ + 1 ≤ d := by omega
        have htime : tP + tQ + 1 ≤ tP + d := by omega
        have hnone := machineRun_none_of_le (P.seq Q) s₀ hnone0 htime
        rw [hu] at hnone
        contradiction

end RegisterAutomata.PSpace.Machine
