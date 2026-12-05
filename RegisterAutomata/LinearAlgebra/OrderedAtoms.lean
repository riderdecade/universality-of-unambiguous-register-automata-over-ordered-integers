import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

/-! Ordered atoms and their free vector space. Rat in Tuple is a data domain;
K is the scalar field. Order automorphisms permute basis labels only. -/
namespace RegisterAutomata.OrderedAtoms

abbrev Tuple (n : Nat) := {a : Fin n → Rat // StrictMono a}
abbrev Vector (K : Type*) [Zero K] (n : Nat) := Tuple n →₀ K

def tupleEquiv {n : Nat} (e : Rat ≃o Rat) : Tuple n ≃ Tuple n where
  toFun a := ⟨e ∘ a.val, e.strictMono.comp a.property⟩
  invFun a := ⟨e.symm ∘ a.val, e.symm.strictMono.comp a.property⟩
  left_inv a := by apply Subtype.ext; funext i; exact e.symm_apply_apply (a.val i)
  right_inv a := by apply Subtype.ext; funext i; exact e.apply_symm_apply (a.val i)

variable {K : Type*} [Field K]

noncomputable def action {n : Nat} (e : Rat ≃o Rat) :
    Vector K n ≃ₗ[K] Vector K n :=
  Finsupp.domLCongr (tupleEquiv e)

theorem action_single {n : Nat} (e : Rat ≃o Rat) (a : Tuple n) (c : K) :
    action e (Finsupp.single a c) = Finsupp.single (tupleEquiv e a) c := by
  exact Finsupp.domLCongr_single _ _ _

theorem action_coefficient {n : Nat} (e : Rat ≃o Rat)
    (v : Vector K n) (a : Tuple n) :
    action e v (tupleEquiv e a) = v a := by
  simp [action, Finsupp.domLCongr_apply, Finsupp.domCongr_apply]

theorem action_id {n : Nat} (v : Vector K n) :
    action (OrderIso.refl Rat) v = v := by
  have he : tupleEquiv (OrderIso.refl Rat) = Equiv.refl (Tuple n) := by
    ext a i
    rfl
  simp [action, he]

theorem action_comp {n : Nat} (e f : Rat ≃o Rat) (v : Vector K n) :
    action f (action e v) = action (e.trans f) v := by
  have he : (tupleEquiv (n := n) e).trans (tupleEquiv f) = tupleEquiv (e.trans f) := by
    ext a i
    rfl
  change ((Finsupp.domLCongr (tupleEquiv e)).trans (Finsupp.domLCongr (tupleEquiv f))) v = _
  rw [Finsupp.domLCongr_trans, he]
  rfl

def Invariant {n : Nat} (W : Submodule K (Vector K n)) : Prop :=
  ∀ (e : Rat ≃o Rat) v, v ∈ W → action e v ∈ W

/-- Erasing the i-th atom is the map whose coefficients are sums over the
i-th open insertion interval. No infinite sum is used in this definition. -/
def erase {n : Nat} (i : Fin (n + 1)) (a : Tuple (n + 1)) : Tuple n :=
  ⟨a.val ∘ i.succAbove, a.property.comp (Fin.strictMono_succAbove i)⟩

noncomputable def eraseMap {n : Nat} (i : Fin (n + 1)) :
    Vector K (n + 1) →ₗ[K] Vector K n :=
  Finsupp.lmapDomain K K (erase i)

theorem eraseMap_single {n : Nat} (i : Fin (n + 1)) (a : Tuple (n + 1)) (c : K) :
    eraseMap i (Finsupp.single a c) = Finsupp.single (erase i a) c := by
  simp [eraseMap, Finsupp.lmapDomain_apply]

theorem erase_tupleEquiv {n : Nat} (i : Fin (n + 1)) (e : Rat ≃o Rat)
    (a : Tuple (n + 1)) :
    erase i (tupleEquiv e a) = tupleEquiv e (erase i a) := rfl

theorem eraseMap_action {n : Nat} (i : Fin (n + 1)) (e : Rat ≃o Rat)
    (v : Vector K (n + 1)) :
    eraseMap i (action e v) = action e (eraseMap i v) := by
  have h : (eraseMap (K := K) i).comp (action e).toLinearMap =
      (action e).toLinearMap.comp (eraseMap i) := by
    apply Finsupp.lhom_ext'
    intro a
    ext c
    simp [erase_tupleEquiv, action_single, eraseMap_single]
  exact LinearMap.congr_fun h v

noncomputable def balancedSpace (K : Type*) [Field K] (n : Nat) : Submodule K (Vector K (n + 1)) :=
  ⨅ i : Fin (n + 1), LinearMap.ker (eraseMap i)

theorem mem_balancedSpace_iff {n : Nat} (v : Vector K (n + 1)) :
    v ∈ balancedSpace K n ↔ ∀ i : Fin (n + 1), eraseMap i v = 0 := by
  simp [balancedSpace]

theorem balancedSpace_invariant (n : Nat) :
    Invariant (balancedSpace K n) := by
  intro e v hv
  rw [mem_balancedSpace_iff] at hv ⊢
  intro i
  rw [eraseMap_action, hv i, map_zero]

end RegisterAutomata.OrderedAtoms
