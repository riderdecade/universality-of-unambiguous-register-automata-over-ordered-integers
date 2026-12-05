import RegisterAutomata.LinearAlgebra.AnchorReduction
import RegisterAutomata.LinearAlgebra.OrbitPatterns

namespace RegisterAutomata.OrderedAtoms

variable {K : Type*} [Field K]

/-- Every realized comparison cell admits at most two anchors per coordinate. -/
theorem realized_indicator_small {n : Nat} (S : Finset Rat) (a : Tuple n) :
    ∃ T : Finset Rat, T.card ≤ 2 * n ∧
      patternIndicator (K := K) S (pattern S a) =
        patternIndicator T (pattern T a) := by
  classical
  obtain ⟨T, hTS, hcard, he⟩ := tuple_anchor_reduction S a
  refine ⟨T, hcard, ?_⟩
  funext b
  have hp : pattern S b = pattern S a ↔ pattern T b = pattern T a := by
    rw [pattern_eq_iff, pattern_eq_iff]
    constructor
    · intro h i x hx
      exact h i x (hTS hx)
    · intro h
      have h' : SamePattern T a b := fun i x hx => (h i x hx).symm
      have h'' := (he b).mp h'
      exact fun i x hx => (h'' i x hx).symm
  simp only [patternIndicator]
  exact if_congr hp rfl rfl

/-- The generating set consists of actual indicators, not arbitrary masks. -/
def SmallIndicators (K : Type*) [Field K] (n : Nat) : Set (Tuple n → K) :=
  {f | ∃ S : Finset Rat, S.card ≤ 2 * n ∧
    ∃ p : Pattern n S, f = patternIndicator S p}

theorem indicator_mem_small_span {n : Nat} (S : Finset Rat) (p : Pattern n S) :
    patternIndicator (K := K) S p ∈ Submodule.span K (SmallIndicators K n) := by
  classical
  by_cases h : ∃ a : Tuple n, pattern S a = p
  · obtain ⟨a, rfl⟩ := h
    obtain ⟨T, hc, he⟩ := realized_indicator_small (K := K) S a
    rw [he]
    exact Submodule.subset_span ⟨T, hc, pattern T a, rfl⟩
  · have hz : patternIndicator (K := K) S p = 0 := by
      funext a
      simp only [patternIndicator, Pi.zero_apply]
      exact if_neg (fun ha => h ⟨a, ha⟩)
    rw [hz]
    exact Submodule.zero_mem _

theorem smallIndicator_span_eq_forms (n : Nat) :
    Submodule.span K (SmallIndicators K n) = forms K n := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro f ⟨S, _, p, rfl⟩
    exact ⟨S, patternIndicator_supported S p⟩
  · rintro f ⟨S, hf⟩
    rw [form_pattern_expansion hf]
    apply Submodule.sum_mem
    intro p _
    exact Submodule.smul_mem _ _ (indicator_mem_small_span S p)

end RegisterAutomata.OrderedAtoms
