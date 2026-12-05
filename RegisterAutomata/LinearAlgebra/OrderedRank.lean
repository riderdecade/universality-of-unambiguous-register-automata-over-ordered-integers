import RegisterAutomata.LinearAlgebra.OrderedAtoms
import RegisterAutomata.LinearAlgebra.InvariantLength

namespace RegisterAutomata.OrderedAtoms

def zeroTuple : Tuple 0 := ⟨Fin.elim0, by intro i; exact Fin.elim0 i⟩

theorem tuple_zero_unique (a : Tuple 0) : a = zeroTuple := by
  apply Subtype.ext
  funext i
  exact Fin.elim0 i

variable {K : Type*} [Field K]

theorem zero_vector_value_ne_zero (v : Vector K 0) (hv : v ≠ 0) :
    v zeroTuple ≠ 0 := by
  intro hz
  apply hv
  ext a
  rw [tuple_zero_unique a]
  exact hz

/-- The zero-atom free space has precisely one basis vector. This is a proof
    of its simple-module base case, with no assumed dimension bound. -/
theorem zero_vector_submodule_two_level (U : Submodule K (Vector K 0)) :
    U = ⊥ ∨ U = ⊤ := by
  classical
  by_cases hU : U = ⊥
  · exact Or.inl hU
  right
  obtain ⟨v, hvU, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  have hv0 := zero_vector_value_ne_zero v hv
  apply top_unique
  intro w _
  have he : (w zeroTuple / v zeroTuple) • v = w := by
    ext a
    simp only [Finsupp.smul_apply, smul_eq_mul]
    rw [tuple_zero_unique a]
    exact div_mul_cancel₀ _ hv0
  rw [← he]
  exact U.smul_mem _ hvU

noncomputable def zeroRankCertificate :
    InvariantLength.RankCertificate (Invariant (K := K) (n := 0)) 1 :=
  InvariantLength.twoLevel ⊤ (Invariant (K := K) (n := 0))
    (fun U _ => zero_vector_submodule_two_level U)

theorem zero_invariant_chainBound :
    InvariantChain.ChainBound (Invariant (K := K) (n := 0)) 1 :=
  zeroRankCertificate.chainBound

end RegisterAutomata.OrderedAtoms
