import RegisterAutomata.LinearAlgebra.OrderedRank
import RegisterAutomata.LinearAlgebra.InvariantActions
import RegisterAutomata.LinearAlgebra.BalanceSpanning

namespace RegisterAutomata.OrderedAtoms

open InvariantLength InvariantActions

variable {K : Type*} [Field K]

noncomputable def atomAction (n : Nat) (e : Rat ≃o Rat) : Vector K n →ₗ[K] Vector K n :=
  (action e).toLinearMap

theorem invariant_iff_stable (n : Nat) (U : Submodule K (Vector K n)) :
    Invariant U ↔ Stable (atomAction n) U := Iff.rfl

noncomputable def allErase (n : Nat) :
    Vector K (n + 1) →ₗ[K] (Fin (n + 1) → Vector K n) :=
  LinearMap.pi (fun i => eraseMap i)

theorem allErase_ker (n : Nat) : LinearMap.ker (allErase (K := K) n) = balancedSpace K n := by
  ext v
  change allErase n v = 0 ↔ v ∈ balancedSpace K n
  rw [mem_balancedSpace_iff]
  exact funext_iff

theorem allErase_intertwines (n : Nat) (e : Rat ≃o Rat) (v : Vector K (n + 1)) :
    allErase n (atomAction (n + 1) e v) =
      finitePiAction (atomAction n) (n + 1) e (allErase n v) := by
  funext i
  exact eraseMap_action i e v

/-- One genuine recursive rank step. Simplicity is an explicitly named
    upstream obligation, to be established by cog extraction and its orbit
    theorem before this construction yields any final ordered-space bound. -/
noncomputable def orderedRankStep (n : Nat) {b : Nat}
    (R : RankCertificate (Invariant (K := K) (n := n)) b)
    (simple : ∀ U : Submodule K (Vector K (n + 1)),
      Invariant U → U ≤ balancedSpace K n → U = ⊥ ∨ U = balancedSpace K n) :
    RankCertificate (Invariant (K := K) (n := n + 1)) (1 + (n + 1) * b) := by
  let act := atomAction (K := K) (n + 1)
  let target := finitePiAction (atomAction (K := K) n) (n + 1)
  let f := allErase (K := K) n
  let kernelEligible : Submodule K (Vector K (n + 1)) → Prop :=
    fun U => Invariant U ∧ U ≤ balancedSpace K n
  let RK : RankCertificate kernelEligible 1 :=
    twoLevel (balancedSpace K n) kernelEligible (fun U hU => simple U hU.1 hU.2)
  let RI : RankCertificate (Stable target) ((n + 1) * b) :=
    finitePowerCertificate (atomAction (K := K) n) R (n + 1)
  apply combine f (Invariant (K := K) (n := n + 1)) kernelEligible (Stable target) RK RI
  · intro U hU
    constructor
    · exact stable_inf act (stable_ker act target f (allErase_intertwines n)) hU
    · rw [allErase_ker]
      exact inf_le_left
  · intro U hU
    exact stable_map act target f (allErase_intertwines n) hU

def RankCertificate.widen {V : Type*} [AddCommGroup V] [Module K V]
    {eligible : Submodule K V → Prop} {a b : Nat}
    (R : InvariantLength.RankCertificate eligible a) (hab : a ≤ b) :
    InvariantLength.RankCertificate eligible b where
  rank := R.rank
  bounded U hU := (R.bounded U hU).trans hab
  strict := R.strict

theorem factorial_step_bound (n : Nat) :
    1 + (n + 1) * (n + 1).factorial ≤ (n + 2).factorial := by
  rw [Nat.factorial_succ (n + 1)]
  have hp := Nat.factorial_pos (n + 1)
  nlinarith

end RegisterAutomata.OrderedAtoms
