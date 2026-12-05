import RegisterAutomata.Statement.Complexity
import RegisterAutomata.Wire.WireIntegerDecision
import RegisterAutomata.Encoding.IntegerBinary

/-! Basic checks on the definitions in `Statement/Complexity.lean`. -/
open Turing RegisterAutomata.PSpace

/-- The start configuration uses exactly the input length: space counts the input. -/
theorem cfgSpace_initList (tm : FinTM2) (x : List (tm.Γ tm.k₀)) :
    cfgSpace tm (initList tm x) = x.length := by
  classical
  unfold cfgSpace initList
  rw [@Finset.sum_eq_single _ _ _ (@Finset.univ tm.K tm.kFin) _ tm.k₀]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (@Finset.mem_univ _ tm.kFin tm.k₀) h
