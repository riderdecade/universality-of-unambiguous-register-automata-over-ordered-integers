import RegisterAutomata.PSpace.Membership.Basic

/-! Self-recursive functions of the decider in polynomial space. -/

namespace RegisterAutomata.PSpace.Mem

open RegisterAutomata.PSpace
open RegisterAutomata.PSpace.Lang
open RegisterAutomata.PSpace.Lang.Lib
open RegisterAutomata.PSpace.Lang.Examples

variable {C β : Type} {μ : C → ℕ} {D : C → Prop} {R : C → ℕ} {env : C → List V}

/-- The recursive-call hypothesis available while proving a body. -/
def Rec (f : MF) (μ : C → ℕ) (arg : C × β → List V) (res : C × β → V)
    (D2 : C × β → Prop) (depth : C × β → ℕ) (q : (C × β) × ℕ) : Prop :=
  ∀ b, D2 b → μ b.1 ≤ μ q.1.1 → depth b < depth q.1 →
    ∃ T, EvalB Dec (arg b) (body f) (res b) T q.2

abbrev Rμ (μ : C → ℕ) : (C × β) × ℕ → ℕ := fun q => μ q.1.1

abbrev RD (f : MF) (μ : C → ℕ) (arg : C × β → List V) (res : C × β → V)
    (D2 : C × β → Prop) (depth : C × β → ℕ) : (C × β) × ℕ → Prop :=
  fun q => D2 q.1 ∧ Rec f μ arg res D2 depth q

abbrev RR : (C × β) × ℕ → ℕ := fun q => q.2

abbrev Renv (arg : C × β → List V) : (C × β) × ℕ → List V := fun q => arg q.1

/-- A call of a self-recursive function. -/
theorem mrec (f : MF) {es : List E} (arg : C × β → List V) (res : C × β → V)
    (D2 : C × β → Prop) (depth : C × β → ℕ) (b0 : C → β)
    (har : ∀ a, (arg (a, b0 a)).length = arity f)
    (hes : SBL Dec μ D R env es (fun a => arg (a, b0 a)))
    (h0 : ∀ a, D a → D2 (a, b0 a))
    (hdepth : Poly (fun q : C × β => μ q.1) D2 depth)
    (hframe : Poly (fun q : C × β => μ q.1) D2 (fun q => frameSize (arg q)))
    (hres : Poly (fun q : C × β => μ q.1) D2 (fun q => V.size (res q)))
    (step : Poly (Rμ μ) (RD f μ arg res D2 depth) (fun q => frameSize (arg q.1)) →
      SB Dec (Rμ μ) (RD f μ arg res D2 depth) RR (Renv arg) (body f)
        (fun q => res q.1)) :
    MB μ D R env (.call f es) (fun a => res (a, b0 a)) := by
  have pf : Poly (Rμ μ) (RD f μ arg res D2 depth) (fun q => frameSize (arg q.1)) :=
    hframe.comap (fun q : (C × β) × ℕ => q.1) fun _ h => h.1
  obtain ⟨S, hS, run⟩ := SB.recursion (P := Dec) f arg res (fun q : C × β => μ q.1)
    D2 depth hdepth (step pf)
  refine SB.call hes (fun a _ => har a) ?_
  have g : Poly μ D (fun a => S (a, b0 a)) := hS.comap (fun a => (a, b0 a)) h0
  refine ⟨frameOf hes (arity f) har,
    hres.comap (fun a => (a, b0 a)) h0, fun a => S (a, b0 a), g, fun a ha => ?_⟩
  obtain ⟨T, h⟩ := run _ (h0 a ha)
  exact ⟨T, h.mono le_rfl (Nat.le_add_right _ _)⟩

/-- A recursive call made while proving the body. -/
theorem mself {C' : Type} {μ' : C' → ℕ} {D' : C' → Prop} {R' : C' → ℕ}
    {env' : C' → List V} (f : MF) {es : List E} {arg : C × β → List V}
    {res : C × β → V} {D2 : C × β → Prop} {depth : C × β → ℕ}
    (g : C' → (C × β) × ℕ) (b : C' → C × β)
    (hes : SBL Dec μ' D' R' env' es (fun a => arg (b a)))
    (har : ∀ a, (arg (b a)).length = arity f)
    (pw : Poly μ' D' (fun a => V.size (res (b a))))
    (hrec : ∀ a, D' a → Rec f μ arg res D2 depth (g a) ∧ D2 (b a) ∧
      μ (b a).1 ≤ μ (g a).1.1 ∧ depth (b a) < depth (g a).1 ∧ (g a).2 = R' a) :
    SB Dec μ' D' R' env' (.call f es) (fun a => res (b a)) := by
  refine SB.callRec hes (fun a _ => har a) pw fun a ha => ?_
  obtain ⟨h, h2, hμ, hd, hr⟩ := hrec a ha
  rw [← hr]
  exact h _ h2 hμ hd

end RegisterAutomata.PSpace.Mem
