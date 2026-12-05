import RegisterAutomata.LinearAlgebra.OrderedAtoms
import RegisterAutomata.LinearAlgebra.InvariantActions

namespace RegisterAutomata.OrderedAtoms

variable {K : Type*} [Field K]

/-- Pointwise fixation of a finite set of data atoms. Scalar coefficients
    are not transformed by the data automorphism. -/
def FixesAtoms (e : Rat ≃o Rat) (S : Finset Rat) : Prop := ∀ x ∈ S, e x = x

/-- Finite atom support for an arbitrary function. This does NOT require
    finitely many nonzero coefficients. In particular, constants qualify. -/
def SupportsForm {n : Nat} (S : Finset Rat) (f : Tuple n → K) : Prop :=
  ∀ e : Rat ≃o Rat, FixesAtoms e S → ∀ a, f (tupleEquiv e a) = f a

omit [Field K] in
theorem supportsForm_mono {n : Nat} {S T : Finset Rat} {f : Tuple n → K}
    (hST : S ⊆ T) (hf : SupportsForm S f) : SupportsForm T f := by
  intro e he a
  exact hf e (fun x hx => he x (hST hx)) a

omit [Field K] in
theorem supportsForm_constant (n : Nat) (c : K) :
    SupportsForm ∅ (fun _ : Tuple n => c) := by
  intro e he a
  rfl

def forms (K : Type*) [Field K] (n : Nat) : Submodule K (Tuple n → K) where
  carrier := {f | ∃ S : Finset Rat, SupportsForm S f}
  zero_mem' := ⟨∅, supportsForm_constant n 0⟩
  add_mem' := by
    rintro f g ⟨S, hS⟩ ⟨T, hT⟩
    refine ⟨S ∪ T, ?_⟩
    intro e he a
    have hs := hS e (fun x hx => he x (Finset.mem_union_left T hx)) a
    have ht := hT e (fun x hx => he x (Finset.mem_union_right S hx)) a
    exact congrArg₂ (· + ·) hs ht
  smul_mem' := by
    rintro c f ⟨S, hS⟩
    refine ⟨S, ?_⟩
    intro e he a
    exact congrArg (fun x : K => c * x) (hS e he a)

abbrev Form (K : Type*) [Field K] (n : Nat) := ↥(forms K n)

def formActionRaw {n : Nat} (e : Rat ≃o Rat) :
    (Tuple n → K) ≃ₗ[K] (Tuple n → K) where
  toFun f := f ∘ tupleEquiv e.symm
  invFun f := f ∘ tupleEquiv e
  left_inv f := by
    funext a
    change f (tupleEquiv e.symm (tupleEquiv e a)) = f a
    exact congrArg f ((tupleEquiv e).symm_apply_apply a)
  right_inv f := by
    funext a
    change f (tupleEquiv e (tupleEquiv e.symm a)) = f a
    exact congrArg f ((tupleEquiv e).apply_symm_apply a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Transport support by conjugation. No least-support theorem is used. -/
theorem supportsForm_action {n : Nat} (e : Rat ≃o Rat)
    {S : Finset Rat} {f : Tuple n → K} (hf : SupportsForm S f) :
    SupportsForm (S.image e) (formActionRaw e f) := by
  intro g hg a
  let h : Rat ≃o Rat := (e.trans g).trans e.symm
  have hh : FixesAtoms h S := by
    intro x hx
    have hge : g (e x) = e x := hg (e x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    change e.symm (g (e x)) = x
    rw [hge, e.symm_apply_apply]
  have hp := hf h hh (tupleEquiv e.symm a)
  have heq : tupleEquiv h (tupleEquiv e.symm a) = tupleEquiv e.symm (tupleEquiv g a) := by
    apply Subtype.ext
    funext i
    change e.symm (g (e (e.symm (a.val i)))) = e.symm (g (a.val i))
    rw [e.apply_symm_apply]
  rw [heq] at hp
  exact hp

theorem formActionRaw_mem {n : Nat} (e : Rat ≃o Rat) {f : Tuple n → K}
    (hf : f ∈ forms K n) : formActionRaw e f ∈ forms K n := by
  obtain ⟨S, hS⟩ := hf
  exact ⟨S.image e, supportsForm_action e hS⟩

def formAction {n : Nat} (e : Rat ≃o Rat) : Form K n →ₗ[K] Form K n where
  toFun f := ⟨formActionRaw e f, formActionRaw_mem e f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem constant_mem_forms (n : Nat) (c : K) : (fun _ : Tuple n => c) ∈ forms K n :=
  ⟨∅, supportsForm_constant n c⟩

end RegisterAutomata.OrderedAtoms
