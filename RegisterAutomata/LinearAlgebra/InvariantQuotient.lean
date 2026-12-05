import RegisterAutomata.LinearAlgebra.InvariantActions

namespace RegisterAutomata.InvariantActions

open InvariantLength

variable {K G V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem stable_comap (act : G → V →ₗ[K] V) (act' : G → W →ₗ[K] W)
    (f : V →ₗ[K] W) (hf : ∀ g v, f (act g v) = act' g (f v))
    {U : Submodule K W} (hU : Stable act' U) : Stable act (U.comap f) := by
  intro g v hv
  change f (act g v) ∈ U
  rw [hf]
  exact hU g _ hv

/-- A genuine equivariant quotient inherits the rank bound of its source. -/
def surjectiveCertificate (act : G → V →ₗ[K] V) (act' : G → W →ₗ[K] W)
    (f : V →ₗ[K] W) (hf : ∀ g v, f (act g v) = act' g (f v))
    (hsurj : Function.Surjective f) {bound : Nat}
    (R : RankCertificate (Stable act) bound) : RankCertificate (Stable act') bound where
  rank U := R.rank (U.comap f)
  bounded _ hU := R.bounded _ (stable_comap act act' f hf hU)
  strict hU hU' hlt := R.strict
    (stable_comap act act' f hf hU) (stable_comap act act' f hf hU')
    (Submodule.comap_strictMono_of_surjective hsurj hlt)

def typePowerAction {I : Type*} (act : G → V →ₗ[K] V) (g : G) :
    (I → V) →ₗ[K] (I → V) where
  toFun v i := act g (v i)
  map_add' x y := by funext i; exact map_add (act g) _ _
  map_smul' c x := by funext i; exact map_smul (act g) _ _

/-- A finite, possibly non-numerically-indexed family of equal spaces has
    cardinality times the single-space rank bound. -/
noncomputable def typePowerCertificate (I : Type*) [Fintype I]
    (act : G → V →ₗ[K] V) {bound : Nat} (R : RankCertificate (Stable act) bound) :
    RankCertificate (Stable (typePowerAction (I := I) act)) (Fintype.card I * bound) := by
  let e := Fintype.equivFin I
  let f : (I → V) →ₗ[K] (Fin (Fintype.card I) → V) := {
    toFun := fun v j => v (e.symm j)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective f := by
    intro x y h
    funext i
    have he := congrFun h (e i)
    simpa only [f, LinearMap.coe_mk, AddHom.coe_mk, e.symm_apply_apply] using he
  exact injectiveCertificate (typePowerAction act) (finitePiAction act (Fintype.card I))
    f (fun _ _ => rfl) hinj (finitePowerCertificate act R (Fintype.card I))

end RegisterAutomata.InvariantActions
