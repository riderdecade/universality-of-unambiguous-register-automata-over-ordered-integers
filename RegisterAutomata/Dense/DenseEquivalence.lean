import RegisterAutomata.Dense.DenseLinearModel
import RegisterAutomata.Dense.BoundedWordCheck

namespace RegisterAutomata.Dense

open OrderedAtoms InvariantActions InvariantChain

def equivalenceBound (q₁ k₁ q₂ k₂ : Nat) : Nat := configBound q₂ k₂ + configBound q₁ k₁

noncomputable def pairConfig {a q₁ k₁ q₂ k₂ : Nat}
    (A : Automaton a q₁ k₁ 0) (B : Automaton a q₂ k₂ 0) (w : List (Letter Rat a)) :
    ConfigForm Rat q₁ k₁ × ConfigForm Rat q₂ k₂ := (configForm A w, configForm B w)

theorem pair_wordSpace_stable {a q₁ k₁ q₂ k₂ : Nat}
    (A : Automaton a q₁ k₁ 0) (B : Automaton a q₂ k₂ 0) (n : Nat) :
    Stable (productAction (configAction (K := Rat) (q := q₁) (k := k₁))
      (configAction (K := Rat) (q := q₂) (k := k₂)))
      (wordSpace (K := Rat) (pairConfig A B) n) := by
  apply wordSpace_stable_of_covariant _ (fun e : Rat ≃o Rat => mapLetter e)
    (pairConfig A B) _ n
  intro e w
  exact Prod.ext (configForm_action A w e) (configForm_action B w e)

theorem pair_chainBound (q₁ k₁ q₂ k₂ : Nat) :
    ChainBound (Stable (productAction (configAction (K := Rat) (q := q₁) (k := k₁))
      (configAction (K := Rat) (q := q₂) (k := k₂)))) (equivalenceBound q₁ k₁ q₂ k₂) :=
  (productCertificate _ _ (configRankCertificate q₁ k₁)
    (configRankCertificate q₂ k₂)).chainBound

theorem acceptanceIndicator_sub_ne_zero_iff {a q₁ k₁ q₂ k₂ : Nat}
    (A : Automaton a q₁ k₁ 0) (B : Automaton a q₂ k₂ 0) (w : List (Letter Rat a)) :
    acceptanceIndicator A w - acceptanceIndicator B w ≠ 0 ↔
      ¬(Accepts A w ↔ Accepts B w) := by
  classical
  by_cases hA : Accepts A w <;> by_cases hB : Accepts B w <;>
    simp [acceptanceIndicator, hA, hB]

/-- A distinguishing word has an explicit computable length bound. This
    conclusion uses the actual semantics and no supplied length hypothesis. -/
theorem short_distinguishing_word {a q₁ k₁ q₂ k₂ : Nat}
    (A : Automaton a q₁ k₁ 0) (B : Automaton a q₂ k₂ 0)
    (hA : Unambiguous A) (hB : Unambiguous B)
    (w : List (Letter Rat a)) (hw : ¬(Accepts A w ↔ Accepts B w)) :
    ∃ u : List (Letter Rat a), u.length ≤ equivalenceBound q₁ k₁ q₂ k₂ ∧
      ¬(Accepts A u ↔ Accepts B u) := by
  obtain ⟨stepA, hsA⟩ := exists_steps hA
  obtain ⟨stepB, hsB⟩ := exists_steps hB
  obtain ⟨outA, hoA⟩ := exists_output hA
  obtain ⟨outB, hoB⟩ := exists_output hB
  let step := fun x => (stepA x).prodMap (stepB x)
  let out : (ConfigForm Rat q₁ k₁ × ConfigForm Rat q₂ k₂) →ₗ[Rat] Rat :=
    outA.comp (LinearMap.fst Rat _ _) - outB.comp (LinearMap.snd Rat _ _)
  have hs : ∀ v x, pairConfig A B (v ++ [x]) = step x (pairConfig A B v) := by
    intro v x
    exact Prod.ext (hsA v x) (hsB v x)
  have ho (v : List (Letter Rat a)) : out (pairConfig A B v) =
      acceptanceIndicator A v - acceptanceIndicator B v := by
    change outA (configForm A v) - outB (configForm B v) = _
    rw [hoA, hoB]
  have hnonzero : out (pairConfig A B w) ≠ 0 := by
    rw [ho]
    exact (acceptanceIndicator_sub_ne_zero_iff A B w).mpr hw
  obtain ⟨u, hlen, hu⟩ := short_witness_of_chainBound (pairConfig A B) step hs out
    _ _ (pair_chainBound q₁ k₁ q₂ k₂) (pair_wordSpace_stable A B) w hnonzero
  refine ⟨u, hlen, ?_⟩
  rw [ho] at hu
  exact (acceptanceIndicator_sub_ne_zero_iff A B u).mp hu

/-- Executable bounded representative search is a complete dense equivalence
    test under the two semantic unambiguity promises. -/
theorem checkBounded_equivalence {a q₁ k₁ q₂ k₂ : Nat}
    (A : Automaton a q₁ k₁ 0) (B : Automaton a q₂ k₂ 0)
    (hA : Unambiguous A) (hB : Unambiguous B) :
    checkBounded A B (equivalenceBound q₁ k₁ q₂ k₂) = true ↔ Equivalent A B := by
  rw [checkBounded_eq_true_iff A B hA hB]
  constructor
  · intro h w
    by_contra hw
    obtain ⟨u, hlen, hu⟩ := short_distinguishing_word A B hA hB w hw
    exact hu (h u hlen)
  · intro h w _
    exact h w

end RegisterAutomata.Dense
