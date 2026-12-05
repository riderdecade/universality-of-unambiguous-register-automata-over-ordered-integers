import RegisterAutomata.LinearAlgebra.ConfigEncoding
import RegisterAutomata.LinearAlgebra.FormLength

namespace RegisterAutomata.OrderedAtoms

variable {K : Type*} [Field K]

/-- Finite atom support for arbitrary functions on the full configuration set. -/
def SupportsConfigForm {q k : Nat} (S : Finset Rat)
    (f : Configuration Dense.Value q k → K) : Prop :=
  ∀ e : Rat ≃o Rat, FixesAtoms e S → ∀ c, f (configEquiv e c) = f c

omit [Field K] in
theorem supportsConfigForm_mono {q k : Nat} {S T : Finset Rat}
    {f : Configuration Dense.Value q k → K} (hST : S ⊆ T)
    (hf : SupportsConfigForm S f) : SupportsConfigForm T f := by
  intro e he c
  exact hf e (fun x hx => he x (hST hx)) c

def configForms (K : Type*) [Field K] (q k : Nat) :
    Submodule K (Configuration Dense.Value q k → K) where
  carrier := {f | ∃ S : Finset Rat, SupportsConfigForm S f}
  zero_mem' := ⟨∅, by intro e he c; rfl⟩
  add_mem' := by
    rintro f g ⟨S, hS⟩ ⟨T, hT⟩
    refine ⟨S ∪ T, ?_⟩
    intro e he c
    have hs := hS e (fun x hx => he x (Finset.mem_union_left T hx)) c
    have ht := hT e (fun x hx => he x (Finset.mem_union_right S hx)) c
    exact congrArg₂ (· + ·) hs ht
  smul_mem' := by
    rintro t f ⟨S, hS⟩
    exact ⟨S, fun e he c => congrArg (fun x : K => t * x) (hS e he c)⟩

abbrev ConfigForm (K : Type*) [Field K] (q k : Nat) := ↥(configForms K q k)

def configActionRaw {q k : Nat} (e : Rat ≃o Rat) :
    (Configuration Dense.Value q k → K) →ₗ[K]
      (Configuration Dense.Value q k → K) where
  toFun f := f ∘ configEquiv e.symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem supportsConfigForm_action {q k : Nat} (e : Rat ≃o Rat)
    {S : Finset Rat} {f : Configuration Dense.Value q k → K}
    (hf : SupportsConfigForm S f) :
    SupportsConfigForm (S.image e) (configActionRaw e f) := by
  intro g hg c
  let h : Rat ≃o Rat := (e.trans g).trans e.symm
  have hh : FixesAtoms h S := by
    intro x hx
    have hge := hg (e x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    change e.symm (g (e x)) = x
    rw [hge, e.symm_apply_apply]
  have hp := hf h hh (configEquiv e.symm c)
  have heq : configEquiv h (configEquiv e.symm c) =
      configEquiv e.symm (configEquiv g c) := by
    refine Prod.ext (by rfl) ?_
    funext i
    change Dense.mapValue h (Dense.mapValue e.symm (c.2 i)) =
      Dense.mapValue e.symm (Dense.mapValue g (c.2 i))
    cases c.2 i with
    | none => rfl
    | some x =>
      change some (e.symm (g (e (e.symm x)))) = some (e.symm (g x))
      rw [e.apply_symm_apply]
  rw [heq] at hp
  exact hp

def configAction {q k : Nat} (e : Rat ≃o Rat) :
    ConfigForm K q k →ₗ[K] ConfigForm K q k where
  toFun f := ⟨configActionRaw e f, by
    obtain ⟨S, hS⟩ := f.property
    exact ⟨S.image e, supportsConfigForm_action e hS⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Field K] in
theorem supportsConfigForm_pullback {q k : Nat}
    {S : Finset Rat} {f : Configuration Dense.Value q k → K}
    (hf : SupportsConfigForm S f) (l : ConfigLabel q k) :
    SupportsForm S (fun a => f (decodeConfig l a)) := by
  intro e he a
  change f (decodeConfig l (tupleEquiv e a)) = f (decodeConfig l a)
  rw [decodeConfig_equivariant]
  exact hf e he (decodeConfig l a)

/-- Pullback into finitely many copies of the actual supported-function module. -/
def configPullback (q k : Nat) :
    ConfigForm K q k →ₗ[K] (ConfigLabel q k → Form K k) where
  toFun f l := ⟨(fun a => f.val (decodeConfig l a)), by
    obtain ⟨S, hS⟩ := f.property
    exact ⟨S, supportsConfigForm_pullback hS l⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem configPullback_injective (q k : Nat) :
    Function.Injective (configPullback (K := K) q k) := by
  intro f g h
  apply Subtype.ext
  funext c
  obtain ⟨l, a, ha⟩ := decodeConfig_surjective c
  have he := congrArg (fun u : ConfigLabel q k → Form K k => (u l).val a) h
  change f.val (decodeConfig l a) = g.val (decodeConfig l a) at he
  rw [ha] at he
  exact he

theorem configPullback_action (q k : Nat) (e : Rat ≃o Rat) (f : ConfigForm K q k) :
    configPullback q k (configAction e f) =
      InvariantActions.typePowerAction (formAction (K := K) (n := k)) e
        (configPullback q k f) := by
  funext l
  apply Subtype.ext
  funext a
  change f.val (configEquiv e.symm (decodeConfig l a)) =
    f.val (decodeConfig l (tupleEquiv e.symm a))
  rw [decodeConfig_equivariant]

def configBound (q k : Nat) : Nat := (q * (k+1)^k) * formBound k

/-- A proved explicit rank certificate for all finitely atom-supported
configuration functions; no unproved orbit partition or finite-length premise. -/
noncomputable def configRankCertificate (q k : Nat) :
    InvariantLength.RankCertificate
      (InvariantActions.Stable (configAction (K := K) (q := q) (k := k)))
      (configBound q k) := by
  have R := InvariantActions.typePowerCertificate (ConfigLabel q k)
    (formAction (K := K) (n := k)) (formRankCertificateBound (K := K) k)
  have T := InvariantActions.injectiveCertificate
    (configAction (K := K) (q := q) (k := k))
    (InvariantActions.typePowerAction (formAction (K := K) (n := k)))
    (configPullback q k) (configPullback_action q k)
    (configPullback_injective q k) R
  simpa only [configLabel_card, configBound] using T

theorem config_invariant_chainBound (q k : Nat) :
    InvariantChain.ChainBound
      (InvariantActions.Stable (configAction (K := K) (q := q) (k := k)))
      (configBound q k) :=
  (configRankCertificate q k).chainBound

end RegisterAutomata.OrderedAtoms
