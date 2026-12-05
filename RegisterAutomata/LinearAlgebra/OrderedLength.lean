import RegisterAutomata.LinearAlgebra.OrderedRankStep
import RegisterAutomata.LinearAlgebra.CogExtraction

namespace RegisterAutomata.OrderedAtoms

variable {K : Type*} [Field K]

/-- Constructed ordered-atom finite-length certificate for every arity.
    Cog simplicity is proved by extraction, not an argument of this theorem. -/
noncomputable def orderedRankCertificate (n : Nat) :
    InvariantLength.RankCertificate (Invariant (K := K) (n := n)) (n + 1).factorial := by
  induction n with
  | zero => exact zeroRankCertificate
  | succ n ih =>
    exact RankCertificate.widen (orderedRankStep n ih (balanced_simple n K))
      (factorial_step_bound n)

/-- No chain of invariant subspaces of the free space on n-element ordered
    rational tuples has more than (n+1)! strict increases. -/
theorem ordered_invariant_chainBound (n : Nat) :
    InvariantChain.ChainBound (Invariant (K := K) (n := n)) (n + 1).factorial :=
  (orderedRankCertificate n).chainBound

end RegisterAutomata.OrderedAtoms
