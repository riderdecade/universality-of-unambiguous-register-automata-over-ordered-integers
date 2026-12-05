import RegisterAutomata.Reduction.CoreUnambiguity
import RegisterAutomata.Reduction.CoreUniversality
import RegisterAutomata.Reduction.IntegerRestriction
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace RegisterAutomata

theorem integer_universal_iff_core {a q k c : Nat} {l h : Int}
    (hlh : l ≤ h) (hzl : l ≤ 0) (hzh : 0 ≤ h)
    (A : Automaton a q k c) (constants : Fin c → Int)
    (hc : ∀ i, l ≤ constants i ∧ constants i ≤ h)
    (hu : Unambiguous A constants (0 : Int)) :
    Universal A constants (0 : Int) ↔
      Universal A (coreInt l h ∘ constants) (coreInt l h 0) := by
  constructor
  · exact integer_universal_implies_core_universal hlh hzl hzh A constants hc
  · exact core_universal_implies_integer hlh hzl hzh A constants hc
      (core_unambiguous_of_integer hlh hzl hzh A constants hc hu)

/-- A computable finite core bound; minimality is not needed by the transfer. -/
def IntegerInput.coreRadius (I : IntegerInput) : Int :=
  ∑ j : Fin I.namedConstantCount, |I.constants j|

theorem IntegerInput.coreRadius_nonneg (I : IntegerInput) : 0 ≤ I.coreRadius := by
  exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem IntegerInput.constants_in_core (I : IntegerInput) (j : Fin I.namedConstantCount) :
    -I.coreRadius ≤ I.constants j ∧ I.constants j ≤ I.coreRadius := by
  apply abs_le.mp
  change |I.constants j| ≤ ∑ i : Fin I.namedConstantCount, |I.constants i|
  exact Finset.single_le_sum (fun i _ => abs_nonneg (I.constants i)) (Finset.mem_univ j)

/-- The complete integer-to-finite-core reduction for every input.
    Decidability over the resulting domain and its effective rational compiler
    remain separate obligations. This theorem alone does not decide universality. -/
theorem IntegerInput.universality_core_equivalence (I : IntegerInput)
    (hu : I.Unambiguous) :
    I.Universal ↔ RegisterAutomata.Universal I.automaton
      (coreInt (-I.coreRadius) I.coreRadius ∘ I.constants)
      (coreInt (-I.coreRadius) I.coreRadius 0) := by
  have hp := I.coreRadius_nonneg
  have hn : -I.coreRadius ≤ 0 := neg_nonpos.mpr hp
  exact integer_universal_iff_core (hn.trans hp) hn hp I.automaton I.constants
    I.constants_in_core hu

end RegisterAutomata
