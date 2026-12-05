import RegisterAutomata.Reduction.IntegerCoreEquivalence
import RegisterAutomata.Reduction.FiniteOrderExtension
import RegisterAutomata.Reduction.SuffixSimulation

namespace RegisterAutomata

/-- Number of all integer points in the computed symmetric core. -/
def IntegerInput.coreSize (I : IntegerInput) : Nat := 2 * I.coreRadius.toNat + 1

theorem IntegerInput.coreRadius_cast (I : IntegerInput) :
    (I.coreRadius.toNat : Int) = I.coreRadius := Int.toNat_of_nonneg I.coreRadius_nonneg

def IntegerInput.coreIndex (I : IntegerInput) (z : Int)
    (hz : -I.coreRadius ≤ z ∧ z ≤ I.coreRadius) : Fin I.coreSize :=
  ⟨(z + I.coreRadius).toNat, by
    have hp := I.coreRadius_nonneg
    have hc := I.coreRadius_cast
    unfold coreSize
    omega⟩

theorem IntegerInput.coreIndex_value (I : IntegerInput) (z : Int)
    (hz : -I.coreRadius ≤ z ∧ z ≤ I.coreRadius) :
    ((I.coreIndex z hz).val : Int) = z + I.coreRadius := by
  exact Int.toNat_of_nonneg (by omega)

/-- Computable indices for the compiler: all core integers, not only constants. -/
def IntegerInput.coreSpec (I : IntegerInput) : Prefix.CoreSpec I.coreSize I.namedConstantCount where
  positive := by unfold coreSize; omega
  zeroAnchor := I.coreIndex 0 (by have h := I.coreRadius_nonneg; omega)
  constantAnchor j := I.coreIndex (I.constants j) (I.constants_in_core j)

def IntegerInput.coreTuple (I : IntegerInput) : Fin I.coreSize → Rat :=
  fun i => ((i.val : Int) - I.coreRadius : Int)

theorem IntegerInput.coreTuple_strictMono (I : IntegerInput) : StrictMono I.coreTuple := by
  intro i j hij
  change (((i.val : Int) - I.coreRadius : Int) : Rat) < (((j.val : Int) - I.coreRadius : Int) : Rat)
  exact_mod_cast sub_lt_sub_right (show (i.val : Int) < j.val by exact_mod_cast hij) I.coreRadius

theorem IntegerInput.coreTuple_index (I : IntegerInput) (z : Int)
    (hz : -I.coreRadius ≤ z ∧ z ≤ I.coreRadius) :
    I.coreTuple (I.coreIndex z hz) = z := by
  unfold coreTuple
  rw [I.coreIndex_value z hz]
  simp

theorem IntegerInput.coreTuple_zero (I : IntegerInput) :
    I.coreTuple I.coreSpec.zeroAnchor = 0 := by
  exact I.coreTuple_index 0 (by have h := I.coreRadius_nonneg; omega)

theorem IntegerInput.coreTuple_constant (I : IntegerInput) (j : Fin I.namedConstantCount) :
    I.coreTuple (I.coreSpec.constantAnchor j) = I.constants j := I.coreTuple_index _ (I.constants_in_core j)

theorem IntegerInput.coreTuple_first (I : IntegerInput) :
    I.coreTuple ⟨0, I.coreSpec.positive⟩ = (-I.coreRadius : Int) := by
  simp [coreTuple]

theorem IntegerInput.coreTuple_last (I : IntegerInput) :
    I.coreTuple ⟨I.coreSize-1, by have := I.coreSpec.positive; omega⟩ = I.coreRadius := by
  have h : (((I.coreSize-1 : Nat) : Int) - I.coreRadius : Int) = I.coreRadius := by
    simp only [coreSize, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat, I.coreRadius_cast]
    omega
  unfold coreTuple
  exact_mod_cast h

theorem IntegerInput.coreTuple_in_core (I : IntegerInput) (i : Fin I.coreSize) :
    ∃ z : Int, -I.coreRadius ≤ z ∧ z ≤ I.coreRadius ∧ I.coreTuple i = z := by
  refine ⟨(i.val : Int) - I.coreRadius, ?_, ?_, rfl⟩
  · have := I.coreRadius_nonneg
    omega
  · have hi := i.isLt
    have hc := I.coreRadius_cast
    unfold coreSize at hi
    omega

theorem IntegerInput.coreDomain_iff_anchorDomain (I : IntegerInput) (x : Rat) :
    CoreDomain (-I.coreRadius) I.coreRadius x ↔ Prefix.AnchorDomain I.coreSpec I.coreTuple x := by
  unfold Prefix.AnchorDomain
  rw [I.coreTuple_first, I.coreTuple_last]
  unfold CoreDomain
  constructor
  · rintro (h | h | ⟨z, hz1, hz2, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨I.coreIndex z ⟨hz1,hz2⟩, (I.coreTuple_index z _).symm⟩)
  · rintro (h | h | ⟨i, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (I.coreTuple_in_core i))

namespace Prefix

abbrev AnchorData {s c : Nat} (spec : CoreSpec s c) (anchors : Fin s → Rat) :=
  {x : Rat // AnchorDomain spec anchors x}

theorem anchorDomain_orderIso {s c : Nat} (spec : CoreSpec s c)
    (source target : Fin s → Rat) (e : Rat ≃o Rat) (he : ∀ i, e (source i) = target i)
    (x : Rat) : AnchorDomain spec target (e x) ↔ AnchorDomain spec source x := by
  unfold AnchorDomain
  simp only [← he, e.lt_iff_lt, e.injective.eq_iff]

end Prefix

/-- Any strictly increasing prefix anchors realize exactly the computed core
plus two dense tails. Constants and initial zero are transported correctly. -/
theorem IntegerInput.core_prefix_orderIso (I : IntegerInput)
    (anchors : Fin I.coreSize → Rat) (ha : StrictMono anchors) :
    ∃ E : CoreData (-I.coreRadius) I.coreRadius ≃o Prefix.AnchorData I.coreSpec anchors,
      (E (coreInt (-I.coreRadius) I.coreRadius 0)).val = anchors I.coreSpec.zeroAnchor ∧
      ∀ j, (E (coreInt (-I.coreRadius) I.coreRadius (I.constants j))).val =
        anchors (I.coreSpec.constantAnchor j) := by
  obtain ⟨e, he⟩ := rational_finite_increasing_extension I.coreTuple anchors I.coreTuple_strictMono ha
  have hd : ∀ x, Prefix.AnchorDomain I.coreSpec anchors (e x) ↔
      CoreDomain (-I.coreRadius) I.coreRadius x := fun x =>
    (Prefix.anchorDomain_orderIso I.coreSpec I.coreTuple anchors e he x).trans
      (I.coreDomain_iff_anchorDomain x).symm
  let E : CoreData (-I.coreRadius) I.coreRadius ≃o Prefix.AnchorData I.coreSpec anchors :=
    { toFun := fun x => ⟨e x, (hd x).mpr x.property⟩
      invFun := fun y => ⟨e.symm y, (hd (e.symm y)).mp (by simpa using y.property)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y)
      map_rel_iff' := e.le_iff_le }
  refine ⟨E, ?_, ?_⟩
  · change e (0 : Rat) = anchors I.coreSpec.zeroAnchor
    rw [← I.coreTuple_zero]
    exact he _
  · intro j
    change e (I.constants j : Rat) = anchors (I.coreSpec.constantAnchor j)
    rw [← I.coreTuple_constant j]
    exact he _

end RegisterAutomata
