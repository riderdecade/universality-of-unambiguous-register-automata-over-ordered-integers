import RegisterAutomata.Encoding.BinaryCodec

namespace RegisterAutomata.PSpace.Lang.Runtime

/-- A binary payload whose numeric value has exactly `k+1` bits ends in a
true most-significant bit. `BinaryCodec.payload` stores bits least-significant
first, so the most-significant bit is the final list element. -/
theorem payload_eq_front_true_of_range (k n : Nat)
    (lower : 2 ^ k ≤ n) (upper : n < 2 ^ (k + 1)) :
    ∃ front, RegisterAutomata.BinaryCodec.payload (k + 1) n = front ++ [true] := by
  induction k generalizing n with
  | zero =>
      have hn : n = 1 := by norm_num at lower upper ⊢; omega
      subst n
      exact ⟨[], by rfl⟩
  | succ k ih =>
      have lower' : 2 ^ k ≤ n / 2 := by
        rw [pow_succ] at lower
        omega
      have upper' : n / 2 < 2 ^ (k + 1) := by
        rw [show k + 1 + 1 = (k + 1).succ by omega, pow_succ] at upper
        omega
      obtain ⟨front, hfront⟩ := ih (n / 2) lower' upper'
      refine ⟨decide (n % 2 = 1) :: front, ?_⟩
      change decide (n % 2 = 1) ::
          RegisterAutomata.BinaryCodec.payload (k + 1) (n / 2) =
        decide (n % 2 = 1) :: front ++ [true]
      rw [hfront]
      rfl

/-- Every canonical payload for a positive natural ends in a true bit. -/
theorem canonical_payload_eq_front_true {n : Nat} (positive : 0 < n) :
    ∃ front,
      RegisterAutomata.BinaryCodec.payload (RegisterAutomata.BinaryBudget.width n) n =
        front ++ [true] := by
  let k := Nat.log 2 n
  have lower : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (Nat.ne_of_gt positive)
  have upper : n < 2 ^ (k + 1) := by
    simpa [k, RegisterAutomata.BinaryBudget.width] using
      RegisterAutomata.BinaryBudget.lt_pow_width n
  simpa [k, RegisterAutomata.BinaryBudget.width] using
    payload_eq_front_true_of_range k n lower upper

theorem width_zero : RegisterAutomata.BinaryBudget.width 0 = 1 := by
  rfl

theorem width_one : RegisterAutomata.BinaryBudget.width 1 = 1 := by
  rfl

theorem width_at_least_two {n : Nat} (h : 2 ≤ n) :
    2 ≤ RegisterAutomata.BinaryBudget.width n := by
  unfold RegisterAutomata.BinaryBudget.width
  have hlog : 0 < Nat.log 2 n := Nat.log_pos (by omega) h
  omega

end RegisterAutomata.PSpace.Lang.Runtime
