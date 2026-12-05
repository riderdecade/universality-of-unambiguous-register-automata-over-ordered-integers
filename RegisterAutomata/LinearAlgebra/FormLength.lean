import RegisterAutomata.LinearAlgebra.FormGenerators
import RegisterAutomata.LinearAlgebra.TupleProjection
import RegisterAutomata.LinearAlgebra.OrderedLength
import RegisterAutomata.LinearAlgebra.InvariantQuotient

namespace RegisterAutomata.OrderedAtoms

variable {K : Type*} [Field K]

noncomputable def familyMap (n : Nat) :
    (GeneratorKind n → Vector K (2*n)) →ₗ[K] Form K n := by
  classical
  exact ∑ k : GeneratorKind n,
    (indicatorMap k.2).comp ((takeVector (by have h := k.1.isLt; omega)).comp
      (LinearMap.proj k))

theorem familyMap_apply (n : Nat) (v : GeneratorKind n → Vector K (2*n)) :
    familyMap n v = ∑ k : GeneratorKind n,
      indicatorMap k.2 (takeVector (by have h := k.1.isLt; omega) (v k)) := by
  classical
  simp [familyMap]

theorem familyMap_surjective (n : Nat) :
    Function.Surjective (familyMap (K := K) n) := by
  classical
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← formGenerator_span (K := K) n]
  apply Submodule.span_le.mpr
  rintro f ⟨⟨k, a⟩, rfl⟩
  obtain ⟨v, hv⟩ := takeVector_surjective (K := K)
    (show k.1.val ≤ 2*n by have h := k.1.isLt; omega) (Finsupp.single a 1)
  refine ⟨Pi.single k v, ?_⟩
  rw [familyMap_apply]
  rw [Finset.sum_eq_single k]
  · simp only [Pi.single_eq_same, hv, indicatorMap_single, one_smul, formGenerator]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem familyMap_action (n : Nat) (e : Rat ≃o Rat)
    (v : GeneratorKind n → Vector K (2*n)) :
    familyMap n (InvariantActions.typePowerAction (atomAction (K := K) (2*n)) e v) =
      formAction e (familyMap n v) := by
  classical
  rw [familyMap_apply, familyMap_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  change indicatorMap k.2 (takeVector _ (action e (v k))) = _
  rw [takeVector_action, indicatorMap_action]

/-- The full space of finitely atom-supported functions, including functions
    with infinitely many nonzero coordinates, has a constructed rank bound. -/
noncomputable def formRankCertificate (n : Nat) :
    InvariantLength.RankCertificate
      (InvariantActions.Stable (formAction (K := K) (n := n)))
      (Fintype.card (GeneratorKind n) * (2*n+1).factorial) := by
  classical
  have R : InvariantLength.RankCertificate
      (InvariantActions.Stable (atomAction (K := K) (2*n))) (2*n+1).factorial :=
    orderedRankCertificate (2*n)
  exact InvariantActions.surjectiveCertificate
    (InvariantActions.typePowerAction (atomAction (K := K) (2*n))) formAction
    (familyMap n) (familyMap_action n) (familyMap_surjective n)
    (InvariantActions.typePowerCertificate (GeneratorKind n) (atomAction (K := K) (2*n)) R)

theorem form_invariant_chainBound (n : Nat) :
    InvariantChain.ChainBound
      (InvariantActions.Stable (formAction (K := K) (n := n)))
      (Fintype.card (GeneratorKind n) * (2*n+1).factorial) :=
  (formRankCertificate n).chainBound

/-- A deliberately coarse, fully computable bound with no semantic input. -/
def formBound (n : Nat) : Nat := (2*n+1) * 3 ^ ((2*n)*n) * (2*n+1).factorial

noncomputable def formRankCertificateBound (n : Nat) :
    InvariantLength.RankCertificate
      (InvariantActions.Stable (formAction (K := K) (n := n))) (formBound n) :=
  RankCertificate.widen (formRankCertificate n)
    (Nat.mul_le_mul_right _ (generatorKind_card_le n))

end RegisterAutomata.OrderedAtoms
