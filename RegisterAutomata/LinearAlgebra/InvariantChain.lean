import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic

/-! Conditional algebraic short-witness theorem. The ordered-atom finite-length
bound it needs is supplied elsewhere. The symmetry group need not be finite. -/
namespace RegisterAutomata.InvariantChain
variable {K V Sigma : Type*} [Field K] [AddCommGroup V] [Module K V]

def wordSpace (cfg : List Sigma → V) (n : Nat) : Submodule K V :=
  Submodule.span K {v | ∃ w : List Sigma, w.length ≤ n ∧ cfg w = v}

theorem wordSpace_mono (cfg : List Sigma → V) :
    Monotone (wordSpace (K := K) cfg) := by
  intro m n hmn
  apply Submodule.span_mono
  rintro v ⟨w, hw, rfl⟩
  exact ⟨w, hw.trans hmn, rfl⟩

theorem cfg_mem_wordSpace (cfg : List Sigma → V) (w : List Sigma) {n : Nat}
    (hw : w.length ≤ n) : cfg w ∈ wordSpace (K := K) cfg n :=
  Submodule.subset_span ⟨w, hw, rfl⟩

theorem step_preserves_plateau (cfg : List Sigma → V)
    (step : Sigma → V →ₗ[K] V)
    (hstep : ∀ w a, cfg (w ++ [a]) = step a (cfg w))
    {n : Nat} (heq : wordSpace (K := K) cfg n = wordSpace cfg (n + 1))
    (a : Sigma) :
    wordSpace cfg n ≤ (wordSpace cfg n).comap (step a) := by
  apply Submodule.span_le.mpr
  rintro v ⟨w, hw, rfl⟩
  change step a (cfg w) ∈ wordSpace cfg n
  rw [← hstep, heq]
  exact cfg_mem_wordSpace cfg _ (by simpa using Nat.add_le_add_right hw 1)

theorem all_cfg_mem_of_plateau (cfg : List Sigma → V)
    (step : Sigma → V →ₗ[K] V)
    (hstep : ∀ w a, cfg (w ++ [a]) = step a (cfg w))
    {n : Nat} (heq : wordSpace (K := K) cfg n = wordSpace cfg (n + 1))
    (w : List Sigma) : cfg w ∈ wordSpace (K := K) cfg n := by
  induction w using List.reverseRecOn with
  | nil => exact cfg_mem_wordSpace (K := K) cfg [] (Nat.zero_le n)
  | append_singleton w a ih =>
      rw [hstep]
      exact step_preserves_plateau cfg step hstep heq a ih

theorem short_witness_of_plateau (cfg : List Sigma → V)
    (step : Sigma → V →ₗ[K] V)
    (hstep : ∀ w a, cfg (w ++ [a]) = step a (cfg w))
    (out : V →ₗ[K] K)
    {n : Nat} (heq : wordSpace (K := K) cfg n = wordSpace cfg (n + 1))
    (w : List Sigma) (hw : out (cfg w) ≠ 0) :
    ∃ u : List Sigma, u.length ≤ n ∧ out (cfg u) ≠ 0 := by
  classical
  by_contra hnone
  have hz : ∀ u : List Sigma, u.length ≤ n → out (cfg u) = 0 := by
    intro u hu
    by_contra hn
    exact hnone ⟨u, hu, hn⟩
  have hker : wordSpace (K := K) cfg n ≤ LinearMap.ker out := by
    apply Submodule.span_le.mpr
    rintro v ⟨u, hu, rfl⟩
    exact hz u hu
  exact hw (hker (all_cfg_mem_of_plateau cfg step hstep heq w))

/-- Bounded length for an explicitly supplied class of subspaces.
An application must prove this property and membership of all word spaces.
It is a hypothesis, not a postulated theorem about the data-atom group. -/
def ChainBound (eligible : Submodule K V → Prop) (B : Nat) : Prop :=
  ∀ C : Fin (B + 2) → Submodule K V,
    (∀ i, eligible (C i)) →
    ¬ (∀ i : Fin (B + 1), C i.castSucc < C i.succ)

theorem plateau_of_chainBound
    (eligible : Submodule K V → Prop) (B : Nat)
    (hbound : ChainBound eligible B)
    (C : Nat → Submodule K V) (hmono : Monotone C)
    (heligible : ∀ n, eligible (C n)) :
    ∃ n, n ≤ B ∧ C n = C (n + 1) := by
  classical
  have hnot := hbound (fun i => C i.val) (fun i => heligible i.val)
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  refine ⟨i.val, Nat.le_of_lt_succ i.isLt, ?_⟩
  have hle : C i.val ≤ C (i.val + 1) := hmono (Nat.le_succ i.val)
  exact eq_of_le_of_not_lt hle hi

/-- Explicit finite witness bound conditional on the upstream length theorem. -/
theorem short_witness_of_chainBound (cfg : List Sigma → V)
    (step : Sigma → V →ₗ[K] V)
    (hstep : ∀ w a, cfg (w ++ [a]) = step a (cfg w))
    (out : V →ₗ[K] K)
    (eligible : Submodule K V → Prop) (B : Nat)
    (hbound : ChainBound eligible B)
    (heligible : ∀ n, eligible (wordSpace (K := K) cfg n))
    (w : List Sigma) (hw : out (cfg w) ≠ 0) :
    ∃ u : List Sigma, u.length ≤ B ∧ out (cfg u) ≠ 0 := by
  obtain ⟨n, hn, heq⟩ := plateau_of_chainBound eligible B hbound
    (wordSpace cfg) (wordSpace_mono cfg) heligible
  obtain ⟨u, hu, ho⟩ := short_witness_of_plateau cfg step hstep out heq w hw
  exact ⟨u, hu.trans hn, ho⟩

end RegisterAutomata.InvariantChain
