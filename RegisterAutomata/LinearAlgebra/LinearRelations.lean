import RegisterAutomata.LinearAlgebra.InvariantChain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace RegisterAutomata.LinearRelations

variable {K I V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Preservation of every finite linear relation is precisely what is needed
    to extend the prescribed generator images to a linear map. -/
theorem exists_linearMap (f : I → V) (g : I → W)
    (hrel : ∀ c : I →₀ K, Finsupp.linearCombination K f c = 0 →
      Finsupp.linearCombination K g c = 0) :
    ∃ T : V →ₗ[K] W, ∀ i, T (f i) = g i := by
  let F := Finsupp.linearCombination K f
  let G := Finsupp.linearCombination K g
  have hk : LinearMap.ker F ≤ LinearMap.ker G := hrel
  let t : LinearMap.range F →ₗ[K] W :=
    ((LinearMap.ker F).liftQ G hk).comp F.quotKerEquivRange.symm.toLinearMap
  obtain ⟨T, hT⟩ := t.exists_extend
  refine ⟨T, ?_⟩
  intro i
  have he : F (Finsupp.single i 1) = f i := by
    simp [F, Finsupp.linearCombination_single]
  have hm : F (Finsupp.single i 1) ∈ LinearMap.range F := ⟨_, rfl⟩
  have ht := LinearMap.congr_fun hT ⟨F (Finsupp.single i 1), hm⟩
  change T (F (Finsupp.single i 1)) =
    (LinearMap.ker F).liftQ G hk (F.quotKerEquivRange.symm ⟨_, hm⟩) at ht
  rw [LinearMap.quotKerEquivRange_symm_apply_image] at ht
  change T (F (Finsupp.single i 1)) = G (Finsupp.single i 1) at ht
  simpa [he, G, Finsupp.linearCombination_single] using ht

theorem exists_word_steps {Sigma : Type*} (cfg : List Sigma → V)
    (hrel : ∀ a, ∀ c : List Sigma →₀ K,
      Finsupp.linearCombination K cfg c = 0 →
      Finsupp.linearCombination K (fun w => cfg (w ++ [a])) c = 0) :
    ∃ step : Sigma → V →ₗ[K] V, ∀ w a, cfg (w ++ [a]) = step a (cfg w) := by
  have h := fun a => exists_linearMap cfg (fun w => cfg (w ++ [a])) (hrel a)
  choose step hstep using h
  exact ⟨step, fun w a => (hstep a w).symm⟩

/-- This interface avoids imposing a locally finite transition matrix on the
    whole infinite configuration space. Actual automata must prove hrel. -/
theorem short_witness {Sigma : Type*} (cfg : List Sigma → V)
    (hrel : ∀ a, ∀ c : List Sigma →₀ K,
      Finsupp.linearCombination K cfg c = 0 →
      Finsupp.linearCombination K (fun w => cfg (w ++ [a])) c = 0)
    (out : V →ₗ[K] K) (eligible : Submodule K V → Prop) (B : Nat)
    (hbound : InvariantChain.ChainBound eligible B)
    (heligible : ∀ n, eligible (InvariantChain.wordSpace (K := K) cfg n))
    (w : List Sigma) (hw : out (cfg w) ≠ 0) :
    ∃ u : List Sigma, u.length ≤ B ∧ out (cfg u) ≠ 0 := by
  obtain ⟨step, hstep⟩ := exists_word_steps cfg hrel
  exact InvariantChain.short_witness_of_chainBound cfg step hstep out
    eligible B hbound heligible w hw

end RegisterAutomata.LinearRelations
