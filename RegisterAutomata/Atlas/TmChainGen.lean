import Mathlib.Computability.TuringMachine.StackTuringMachine

/-!
Generic composition `TM2 → TM1 → TM0` of Mathlib's emulators: finite support and the
shape of the output tape.
-/

open Turing

namespace TmChainAux

section
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ : Type} [Inhabited Λ]
  {σ : Type} [Inhabited σ]

/-- The TM0 machine obtained from a TM2 machine. -/
abbrev toTM0 (M : Λ → TM2.Stmt Γ Λ σ) :
    TM0.Machine (TM2to1.Γ' K Γ) (TM1to0.Λ' (TM2to1.tr M)) :=
  TM1to0.tr (TM2to1.tr M)

theorem toTM0_supports [Fintype σ] (M : Λ → TM2.Stmt Γ Λ σ) {S : Finset Λ}
    (ss : TM2.Supports M S) :
    TM0.Supports (toTM0 M) ↑(TM1to0.trStmts (TM2to1.tr M) (TM2to1.trSupp M S)) :=
  TM1to0.tr_supports _ (TM2to1.tr_supports M ss)

theorem toTM0_eval (M : Λ → TM2.Stmt Γ Λ σ) (k : K) (L : List (Γ k)) {L₂ : List (Γ k)}
    (H₂ : L₂ ∈ TM2.eval M k L) :
    ∃ L₁ ∈ TM0.eval (toTM0 M) (TM2to1.trInit k L),
      ∃ L' : ListBlank (∀ k, Option (Γ k)), TM2to1.addBottom L' = L₁ ∧
        L'.map (proj k) = ListBlank.mk (L₂.map some).reverse := by
  have hdom : (TM1.eval (TM2to1.tr M) (TM2to1.trInit k L)).Dom :=
    (TM2to1.tr_eval_dom M k L).2 (Part.dom_iff_mem.2 ⟨_, H₂⟩)
  obtain ⟨L₁, h₁⟩ := Part.dom_iff_mem.1 hdom
  obtain ⟨S, L', h1, h2, h3⟩ := TM2to1.tr_eval M k L h₁ H₂
  refine ⟨L₁, ?_, L', h1, ?_⟩
  · rw [toTM0, TM1to0.tr_eval]; exact h₁
  · rw [h2 k, h3]

end

end TmChainAux
