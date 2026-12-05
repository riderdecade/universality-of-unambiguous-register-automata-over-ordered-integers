import RegisterAutomata.LinearAlgebra.InvariantChain
import Mathlib.LinearAlgebra.Span.Basic

namespace RegisterAutomata.InvariantLength

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- A bounded integer rank that strictly increases on the specified subspaces.
    Concrete applications must construct it, not assume it for the target space. -/
structure RankCertificate (eligible : Submodule K V → Prop) (bound : Nat) where
  rank : Submodule K V → Nat
  bounded : ∀ U, eligible U → rank U ≤ bound
  strict : ∀ {U U'}, eligible U → eligible U' → U < U' → rank U < rank U'

theorem RankCertificate.mono {eligible : Submodule K V → Prop} {bound : Nat}
    (R : RankCertificate eligible bound) {U U' : Submodule K V}
    (hU : eligible U) (hU' : eligible U') (hle : U ≤ U') : R.rank U ≤ R.rank U' := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (R.strict hU hU' hlt).le

/-- A certificate gives the precise finite-chain premise used by the already
    proved plateau theorem. This step adds no mathematical length assumption. -/
theorem RankCertificate.chainBound {eligible : Submodule K V → Prop} {bound : Nat}
    (R : RankCertificate eligible bound) : InvariantChain.ChainBound eligible bound := by
  intro C hC hstrict
  have lower : ∀ i : Fin (bound + 2), i.val ≤ R.rank (C i) := by
    intro i
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hlt := R.strict (hC i.castSucc) (hC i.succ) (hstrict i)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt)
  have hl := lower (Fin.last (bound + 1))
  have hu := R.bounded _ (hC (Fin.last (bound + 1)))
  simp only [Fin.val_last] at hl
  omega

/-- Kernel/image charging as an explicit rank sum. Both projected classes must
    have independently constructed certificates and contain the relevant images. -/
def combine (f : V →ₗ[K] W)
    (eligible : Submodule K V → Prop)
    (kernelEligible : Submodule K V → Prop)
    (imageEligible : Submodule K W → Prop)
    {a b : Nat} (RK : RankCertificate kernelEligible a)
    (RI : RankCertificate imageEligible b)
    (hk : ∀ U, eligible U → kernelEligible (LinearMap.ker f ⊓ U))
    (hi : ∀ U, eligible U → imageEligible (U.map f)) :
    RankCertificate eligible (a + b) where
  rank U := RK.rank (LinearMap.ker f ⊓ U) + RI.rank (U.map f)
  bounded U hU := Nat.add_le_add (RK.bounded _ (hk U hU)) (RI.bounded _ (hi U hU))
  strict hU hU' hlt := by
    have hkm := RK.mono (hk _ hU) (hk _ hU') (inf_le_inf_left _ hlt.le)
    have him := RI.mono (hi _ hU) (hi _ hU') (Submodule.map_mono hlt.le)
    rcases Submodule.map_strict_mono_or_ker_sup_lt_ker_sup f hlt with himg | hker
    · exact Nat.add_lt_add_of_le_of_lt hkm (RI.strict (hi _ hU) (hi _ hU') himg)
    · exact Nat.add_lt_add_of_lt_of_le (RK.strict (hk _ hU) (hk _ hU') hker) him

/-- The only eligible subspaces of a simple module are zero and the whole
    module. The proof of this two-level property is an explicit argument. -/
noncomputable def twoLevel (top : Submodule K V)
    (eligible : Submodule K V → Prop)
    (hlevels : ∀ U, eligible U → U = ⊥ ∨ U = top) :
    RankCertificate eligible 1 where
  rank U := if U = ⊥ then 0 else 1
  bounded U _ := by split_ifs <;> omega
  strict {U U'} hU hU' hlt := by
    have hUb : U = ⊥ := by
      rcases hlevels U hU with h | h
      · exact h
      · rcases hlevels U' hU' with h' | h'
        · subst U'
          exact False.elim (not_lt_of_ge bot_le hlt)
        · rw [h, h'] at hlt
          exact False.elim (lt_irrefl _ hlt)
    have hU'b : U' ≠ ⊥ := by
      intro h
      rw [hUb, h] at hlt
      exact lt_irrefl _ hlt
    simp [hUb, hU'b]

/-- An injective image on the eligible subspaces transports an already proved
    certificate. The kernel condition is explicitly checked at each subspace. -/
def ofImage (f : V →ₗ[K] W)
    (eligible : Submodule K V → Prop) (imageEligible : Submodule K W → Prop)
    {bound : Nat} (R : RankCertificate imageEligible bound)
    (hi : ∀ U, eligible U → imageEligible (U.map f))
    (hk : ∀ U, eligible U → LinearMap.ker f ⊓ U = ⊥) :
    RankCertificate eligible bound where
  rank U := R.rank (U.map f)
  bounded U hU := R.bounded _ (hi U hU)
  strict hU hU' hlt := R.strict (hi _ hU) (hi _ hU')
    (Submodule.map_strict_mono_of_ker_inf_eq hlt ((hk _ hU).trans (hk _ hU').symm))

/-- Product ranks are constructed from the two factor ranks using projection
    and its kernel. The supplied closure conditions express equivariance in
    applications; they are not a finite-dimensionality hypothesis. -/
def product
    (eligible : Submodule K (V × W) → Prop)
    (leftEligible : Submodule K V → Prop) (rightEligible : Submodule K W → Prop)
    {a b : Nat} (RL : RankCertificate leftEligible a) (RR : RankCertificate rightEligible b)
    (hl : ∀ U, eligible U → leftEligible (U.map (LinearMap.fst K V W)))
    (hr : ∀ U, eligible U → rightEligible
      ((LinearMap.ker (LinearMap.fst K V W) ⊓ U).map (LinearMap.snd K V W))) :
    RankCertificate eligible (b + a) := by
  let f := LinearMap.fst K V W
  let g := LinearMap.snd K V W
  let kernelEligible : Submodule K (V × W) → Prop :=
    fun U => U ≤ LinearMap.ker f ∧ rightEligible (U.map g)
  have hk : ∀ U, kernelEligible U → LinearMap.ker g ⊓ U = ⊥ := by
    intro U hU
    apply le_antisymm ?_ bot_le
    intro x hx
    have hx1 : x.1 = 0 := hU.1 hx.2
    have hx2 : x.2 = 0 := hx.1
    exact Prod.ext hx1 hx2
  let RK := ofImage g kernelEligible rightEligible RR (fun _ hU => hU.2) hk
  exact combine f eligible kernelEligible leftEligible RK RL
    (fun U hU => ⟨inf_le_left, hr U hU⟩) hl

end RegisterAutomata.InvariantLength
