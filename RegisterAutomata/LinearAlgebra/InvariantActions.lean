import RegisterAutomata.LinearAlgebra.InvariantLength
import Mathlib.LinearAlgebra.Prod

namespace RegisterAutomata.InvariantActions

open InvariantLength

variable {K G V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Closure under an arbitrary indexed family of linear maps. The index type
need not be finite and no group laws are assumed. -/
def Stable (act : G → V →ₗ[K] V) (U : Submodule K V) : Prop :=
  ∀ g v, v ∈ U → act g v ∈ U

theorem stable_inf (act : G → V →ₗ[K] V) {U U' : Submodule K V}
    (hU : Stable act U) (hU' : Stable act U') : Stable act (U ⊓ U') := by
  intro g v hv
  exact ⟨hU g v hv.1, hU' g v hv.2⟩

theorem stable_map (act : G → V →ₗ[K] V) (act' : G → W →ₗ[K] W)
    (f : V →ₗ[K] W) (hf : ∀ g v, f (act g v) = act' g (f v))
    {U : Submodule K V} (hU : Stable act U) : Stable act' (U.map f) := by
  intro g w hw
  obtain ⟨v, hv, rfl⟩ := hw
  exact ⟨act g v, hU g v hv, hf g v⟩

theorem stable_ker (act : G → V →ₗ[K] V) (act' : G → W →ₗ[K] W)
    (f : V →ₗ[K] W) (hf : ∀ g v, f (act g v) = act' g (f v)) :
    Stable act (LinearMap.ker f) := by
  intro g v hv
  change f (act g v) = 0
  rw [hf g v, LinearMap.mem_ker.mp hv, map_zero]

/-- Pull a previously constructed rank certificate back along an injective
intertwining map. No new finite-length assumption is introduced. -/
def injectiveCertificate (act : G → V →ₗ[K] V) (act' : G → W →ₗ[K] W)
    (f : V →ₗ[K] W) (hf : ∀ g v, f (act g v) = act' g (f v))
    (hinj : Function.Injective f) {a : Nat} (R : RankCertificate (Stable act') a) :
    RankCertificate (Stable act) a :=
  ofImage f (Stable act) (Stable act') R
    (fun _ hU => stable_map act act' f hf hU)
    (fun _ _ => by rw [LinearMap.ker_eq_bot.mpr hinj, bot_inf_eq])

def productAction (act : G → V →ₗ[K] V) (act' : G → W →ₗ[K] W)
    (g : G) : (V × W) →ₗ[K] (V × W) where
  toFun v := (act g v.1, act' g v.2)
  map_add' x y := by simp
  map_smul' c x := by simp

/-- Product bound is the sum of the two supplied, already proved bounds. -/
def productCertificate (act : G → V →ₗ[K] V) (act' : G → W →ₗ[K] W)
    {a b : Nat} (R : RankCertificate (Stable act) a)
    (R' : RankCertificate (Stable act') b) :
    RankCertificate (Stable (productAction act act')) (b + a) := by
  apply InvariantLength.product (Stable (productAction act act')) (Stable act) (Stable act') R R'
  · intro U hU
    exact stable_map _ _ (LinearMap.fst K V W) (fun _ _ => rfl) hU
  · intro U hU
    exact stable_map _ _ (LinearMap.snd K V W) (fun _ _ => rfl)
      (stable_inf _ (stable_ker _ _ (LinearMap.fst K V W) (fun _ _ => rfl)) hU)

/-- Every subspace of a zero module is equal, so strict inclusions are impossible. -/
def zeroCertificate [Subsingleton V] (act : G → V →ₗ[K] V) :
    RankCertificate (Stable act) 0 where
  rank _ := 0
  bounded _ _ := le_rfl
  strict {U U'} _ _ hlt := by
    have hle : U' ≤ U := by
      intro v _
      have : v = 0 := Subsingleton.elim _ _
      rw [this]
      exact U.zero_mem
    exact False.elim (not_lt_of_ge hle hlt)

def finitePiAction (act : G → V →ₗ[K] V) (n : Nat) (g : G) :
    (Fin n → V) →ₗ[K] (Fin n → V) where
  toFun v i := act g (v i)
  map_add' x y := by funext i; exact map_add (act g) _ _
  map_smul' c x := by funext i; exact map_smul (act g) _ _

/-- Explicit splitting of the first coordinate; no dimension theorem is used. -/
def finSuccSplit (n : Nat) : (Fin (n+1) → V) ≃ₗ[K] V × (Fin n → V) where
  toFun v := (v 0, fun i => v i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv p := by cases p; rfl
  map_add' x y := rfl
  map_smul' c x := rfl

/-- A genuinely constructed bound for all finite coordinate powers. The only
length input is a certificate for one copy, not for the target finite power. -/
def finitePowerCertificate (act : G → V →ₗ[K] V) {a : Nat}
    (R : RankCertificate (Stable act) a) (n : Nat) :
    RankCertificate (Stable (finitePiAction act n)) (n * a) := by
  induction n with
  | zero => simpa only [Nat.zero_mul] using zeroCertificate (finitePiAction act 0)
  | succ n ih =>
    have RP := productCertificate act (finitePiAction act n) R ih
    have RT := injectiveCertificate (finitePiAction act (n+1))
      (productAction act (finitePiAction act n)) (finSuccSplit (K := K) (V := V) n).toLinearMap
      (fun _ _ => rfl) (finSuccSplit (K := K) (V := V) n).injective RP
    simpa only [Nat.succ_mul] using RT

end RegisterAutomata.InvariantActions
