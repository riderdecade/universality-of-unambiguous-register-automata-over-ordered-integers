import RegisterAutomata.LinearAlgebra.LinearRelations
import Mathlib.Data.Set.Finite.Basic

namespace RegisterAutomata.UniqueFlow

variable {K I X Y : Type*} [Field K]

noncomputable def indicator (P : I → X → Prop) (i : I) (x : X) : K := by
  classical
  exact if P i x then 1 else 0

/-- Only predecessors of each individual indexed row must be unique. The
    relation itself may have infinitely many predecessors at every target. -/
theorem preserves_relations (P : I → X → Prop) (Q : I → Y → Prop) (R : X → Y → Prop)
    (hq : ∀ i y, Q i y ↔ ∃ x, P i x ∧ R x y)
    (hunique : ∀ i y x x', P i x → R x y → P i x' → R x' y → x = x')
    (c : I →₀ K)
    (hc : Finsupp.linearCombination K (indicator (K := K) P) c = 0) :
    Finsupp.linearCombination K (indicator (K := K) Q) c = 0 := by
  classical
  funext y
  have finitePred (i : I) : {x | P i x ∧ R x y}.Finite :=
    Set.Subsingleton.finite (fun x hx x' hx' => hunique i y x x' hx.1 hx.2 hx'.1 hx'.2)
  let S : Finset X := c.support.biUnion (fun i => (finitePred i).toFinset)
  have hcover (i : I) (hi : i ∈ c.support) (x : X) (hx : P i x ∧ R x y) : x ∈ S :=
    Finset.mem_biUnion.mpr ⟨i, hi, (finitePred i).mem_toFinset.mpr hx⟩
  have row (i : I) (hi : i ∈ c.support) :
      indicator (K := K) Q i y =
        ∑ x ∈ S, if R x y then indicator P i x else 0 := by
    by_cases h : Q i y
    · obtain ⟨x, hp, hr⟩ := (hq i y).mp h
      rw [Finset.sum_eq_single x]
      · simp [indicator, h, hr, hp]
      · intro x' _ hne
        by_cases hr' : R x' y
        · have hnp : ¬P i x' := fun hp' => hne (hunique i y x' x hp' hr' hp hr)
          simp [hr', indicator, hnp]
        · simp [hr']
      · intro hx
        exact False.elim (hx (hcover i hi x ⟨hp,hr⟩))
    · have hn (x : X) : ¬(P i x ∧ R x y) := fun hx => h ((hq i y).mpr ⟨x,hx⟩)
      have hz (x : X) : (if R x y then indicator (K := K) P i x else 0) = 0 := by
        by_cases hr : R x y
        · have hnp : ¬P i x := fun hp => hn x ⟨hp,hr⟩
          simp [hr, indicator, hnp]
        · simp [hr]
      simp only [hz, Finset.sum_const_zero]
      simp [indicator, h]
  have hcPoint (x : X) : ∑ i ∈ c.support, c i * indicator P i x = (0 : K) := by
    have h := congrFun hc x
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] using h
  change (Finsupp.linearCombination K (indicator Q) c) y = 0
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  calc
    (∑ i ∈ c.support, c i * indicator Q i y) =
        ∑ i ∈ c.support, ∑ x ∈ S, c i * (if R x y then indicator P i x else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [row i hi, Finset.mul_sum]
    _ = ∑ x ∈ S, ∑ i ∈ c.support, c i * (if R x y then indicator P i x else 0) :=
      Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      by_cases hr : R x y
      · simpa only [hr, ite_true] using hcPoint x
      · simp [hr]

end RegisterAutomata.UniqueFlow
