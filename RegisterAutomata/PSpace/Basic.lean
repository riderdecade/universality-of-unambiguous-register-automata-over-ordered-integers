import RegisterAutomata.Statement.Complexity
import RegisterAutomata.Wire.WireIntegerDecision
import RegisterAutomata.Encoding.IntegerBinary
import RegisterAutomata.Wire.WireFaithful

namespace RegisterAutomata.PSpace

open Turing

@[simp]
theorem run_zero (tm : FinTM2) (x : List (tm.Γ tm.k₀)) :
    run tm x 0 = some (initList tm x) := by
  rfl

theorem run_succ (tm : FinTM2) (x : List (tm.Γ tm.k₀)) (t : ℕ) :
    run tm x (t + 1) = (run tm x t).bind tm.step := by
  rw [show t + 1 = t.succ by omega]
  exact Function.iterate_succ_apply' _ _ _

theorem run_none_of_le (tm : FinTM2) (x : List (tm.Γ tm.k₀)) {t u : ℕ}
    (halted : run tm x t = none) (htu : t ≤ u) :
    run tm x u = none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htu
  clear htu
  induction d with
  | zero => simpa using halted
  | succ d ih =>
      rw [Nat.add_succ, run_succ, ih]
      rfl

theorem run_of_outputs (tm : FinTM2) (x : List (tm.Γ tm.k₀))
    (y : List (tm.Γ tm.k₁)) (h : TM2Outputs tm x (some y)) :
    ∃ t,
      run tm x t = some (haltList tm y) ∧
        run tm x (t + 1) = none := by
  rcases h with ⟨t, ht⟩
  have hrun : run tm x t = some (haltList tm y) := by
    have hbind : (flip bind tm.step : Option tm.Cfg → Option tm.Cfg) =
        (fun o => o.bind tm.step) := by
      funext o
      rfl
    rw [hbind] at ht
    simpa [run] using ht
  refine ⟨t, hrun, ?_⟩
  rw [run_succ, hrun]
  rfl

theorem promise_yes_iff (I : IntegerInput) (hunambiguous : I.Unambiguous) :
    Promise (IntegerBinary.encode (WireAutomaton.integerWire I)) ∧
      (Yes (IntegerBinary.encode (WireAutomaton.integerWire I)) ↔ I.Universal) := by
  constructor
  · exact ⟨I, rfl, hunambiguous⟩
  · constructor
    · rintro ⟨J, hencode, -, huniversal⟩
      have hwire : WireAutomaton.integerWire I = WireAutomaton.integerWire J :=
        IntegerBinary.encode_injective hencode
      exact (WireAutomaton.integerWire_determines_universal hwire).mpr huniversal
    · intro huniversal
      exact ⟨I, rfl, hunambiguous, huniversal⟩

end RegisterAutomata.PSpace
