import RegisterAutomata.PSpace.Basic

namespace RegisterAutomata.PSpace.Machine

/-- A finite family of finite stack alphabets with designated input and output stacks. -/
structure Layout where
  K : Type
  [fintypeK : Fintype K]
  [decidableEqK : DecidableEq K]
  Γ : K → Type
  [fintypeΓ : ∀ k, Fintype (Γ k)]
  [decidableEqΓ : ∀ k, DecidableEq (Γ k)]
  k₀ : K
  k₁ : K

attribute [instance] Layout.fintypeK Layout.decidableEqK
  Layout.fintypeΓ Layout.decidableEqΓ

/-- The dependent family of stacks belonging to a layout. -/
abbrev Stacks (L : Layout) := ∀ k, List (L.Γ k)

/-- Total number of cells in all stacks. -/
def total (L : Layout) (s : Stacks L) : ℕ :=
  ∑ k, (s k).length

@[simp]
theorem total_nonnegative (L : Layout) (s : Stacks L) : 0 ≤ total L s :=
  Nat.zero_le _

end RegisterAutomata.PSpace.Machine
