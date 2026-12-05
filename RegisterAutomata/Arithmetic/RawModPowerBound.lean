import RegisterAutomata.Arithmetic.RawModPower

/-! Bounds for the natural-number summation accumulators. -/
namespace RegisterAutomata.RawMod

theorem square_accumulator_bound (M : Nat → Nat → Nat) {m : Nat} (hm : 0<m)
    (n fuel e i j count : Nat) :
    MatrixEntry.foldSum (fun z => power M m n fuel e i z * power M m n fuel e z j)
      count 0 ≤ count*(m*m) := by
  apply accumulator_bound
  intro z _
  exact Nat.mul_le_mul (Nat.le_of_lt (power_lt M hm n fuel e i z))
    (Nat.le_of_lt (power_lt M hm n fuel e z j))

theorem odd_accumulator_bound (M : Nat → Nat → Nat) {m : Nat} (hm : 0<m)
    (n fuel e i j count : Nat) :
    MatrixEntry.foldSum (fun z =>
      sum (fun w => power M m n fuel e i w * power M m n fuel e w z) m n * (M z j % m))
      count 0 ≤ count*(m*m) := by
  apply accumulator_bound
  intro z _
  exact Nat.mul_le_mul (Nat.le_of_lt (sum_lt _ hm n)) (Nat.le_of_lt (Nat.mod_lt _ hm))

end RegisterAutomata.RawMod
