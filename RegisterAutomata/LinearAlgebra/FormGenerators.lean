import RegisterAutomata.LinearAlgebra.SmallIndicators
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace RegisterAutomata.OrderedAtoms

variable {K : Type*} [Field K]

abbrev IndexedPattern (n s : Nat) := Fin n → Fin s → Ordering

def indexedPattern {n s : Nat} (a : Tuple s) (b : Tuple n) : IndexedPattern n s :=
  fun i j => cmp (b.val i) (a.val j)

noncomputable def indexedIndicatorRaw {n s : Nat}
    (a : Tuple s) (p : IndexedPattern n s) : Tuple n → K :=
  fun b => if indexedPattern a b = p then 1 else 0

theorem indexedIndicator_supported {n s : Nat} (a : Tuple s) (p : IndexedPattern n s) :
    SupportsForm (Finset.univ.image a.val) (indexedIndicatorRaw (K := K) a p) := by
  classical
  apply (supportsForm_iff_pattern _ _).mpr
  intro b c h
  have he : indexedPattern a b = indexedPattern a c := by
    funext i j
    exact h i (a.val j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  simp only [indexedIndicatorRaw, he]

noncomputable def indexedIndicator {n s : Nat}
    (a : Tuple s) (p : IndexedPattern n s) : Form K n :=
  ⟨indexedIndicatorRaw a p, ⟨_, indexedIndicator_supported a p⟩⟩

/-- The data automorphism moves anchor values, not the finite comparison matrix. -/
theorem indexedIndicator_action {n s : Nat} (e : Rat ≃o Rat)
    (a : Tuple s) (p : IndexedPattern n s) :
    formAction e (indexedIndicator (K := K) a p) =
      indexedIndicator (tupleEquiv e a) p := by
  apply Subtype.ext
  funext b
  have he : indexedPattern a (tupleEquiv e.symm b) =
      indexedPattern (tupleEquiv e a) b := by
    funext i j
    change cmp (e.symm (b.val i)) (a.val j) = cmp (b.val i) (e (a.val j))
    have h := cmp_orderIso e (e.symm (b.val i)) (a.val j)
    rw [e.apply_symm_apply] at h
    exact h.symm
  change (if indexedPattern a (tupleEquiv e.symm b) = p then (1 : K) else 0) =
    (if indexedPattern (tupleEquiv e a) b = p then 1 else 0)
  rw [he]

/-- Sorting a finite anchor set loses no comparison cell, including the empty set. -/
theorem indicator_indexed {n : Nat} (S : Finset Rat) (p : Pattern n S) :
    ∃ a : Tuple S.card, ∃ q : IndexedPattern n S.card,
      patternIndicator (K := K) S p = indexedIndicatorRaw a q := by
  classical
  let a : Tuple S.card := ⟨S.orderEmbOfFin rfl, (S.orderEmbOfFin rfl).strictMono⟩
  let q : IndexedPattern n S.card := fun i j =>
    p i ⟨a.val j, S.orderEmbOfFin_mem rfl j⟩
  refine ⟨a, q, ?_⟩
  funext b
  have he : pattern S b = p ↔ indexedPattern a b = q := by
    constructor
    · intro h
      funext i j
      exact congrFun (congrFun h i) ⟨a.val j, S.orderEmbOfFin_mem rfl j⟩
    · intro h
      funext i x
      obtain ⟨j, hj⟩ := (S.orderIsoOfFin rfl).surjective x
      have hval : a.val j = x.val := congrArg Subtype.val hj
      have hh := congrFun (congrFun h i) j
      change cmp (b.val i) (a.val j) = p i ⟨a.val j, _⟩ at hh
      simpa only [hval, pattern] using hh
  exact if_congr he rfl rfl

/-- One equivariant free-space map for each finite comparison matrix. -/
noncomputable def indicatorMap {n s : Nat} (p : IndexedPattern n s) :
    Vector K s →ₗ[K] Form K n :=
  Finsupp.linearCombination K (fun a => indexedIndicator a p)

theorem indicatorMap_single {n s : Nat} (p : IndexedPattern n s)
    (a : Tuple s) (c : K) :
    indicatorMap p (Finsupp.single a c) = c • indexedIndicator a p := by
  exact Finsupp.linearCombination_single K c a

theorem indicatorMap_action {n s : Nat} (p : IndexedPattern n s)
    (e : Rat ≃o Rat) (v : Vector K s) :
    indicatorMap p (action e v) = formAction e (indicatorMap p v) := by
  have h : (indicatorMap (K := K) p).comp (action e).toLinearMap =
      (formAction e).comp (indicatorMap p) := by
    apply Finsupp.lhom_ext'
    intro a
    apply LinearMap.ext
    intro c
    change indicatorMap p (action e (Finsupp.single a c)) =
      formAction e (indicatorMap p (Finsupp.single a c))
    rw [action_single, indicatorMap_single, indicatorMap_single,
      map_smul, indexedIndicator_action]
  exact LinearMap.congr_fun h v

/-- This is a finite type of generator families; data anchors remain infinite. -/
abbrev GeneratorKind (n : Nat) := (s : Fin (2*n+1)) × IndexedPattern n s.val

abbrev GeneratorLabel (n : Nat) := (k : GeneratorKind n) × Tuple k.1.val

noncomputable def formGenerator {n : Nat} (g : GeneratorLabel n) : Form K n :=
  indexedIndicator g.2 g.1.2

theorem formGenerator_span (n : Nat) :
    Submodule.span K (Set.range (formGenerator (K := K) (n := n))) = ⊤ := by
  classical
  let U := Submodule.span K (Set.range (formGenerator (K := K) (n := n)))
  have hsub : forms K n ≤ U.map (forms K n).subtype := by
    conv_lhs => rw [← smallIndicator_span_eq_forms n]
    apply Submodule.span_le.mpr
    rintro f ⟨S, hc, p, rfl⟩
    obtain ⟨a, q, he⟩ := indicator_indexed (K := K) S p
    let k : GeneratorKind n := ⟨⟨S.card, by omega⟩, q⟩
    let g : GeneratorLabel n := ⟨k, a⟩
    refine ⟨formGenerator g, Submodule.subset_span ⟨g, rfl⟩, ?_⟩
    exact he.symm
  apply top_unique
  intro f _
  obtain ⟨g, hg, he⟩ := hsub f.property
  have hgf : g = f := Subtype.ext he
  exact hgf ▸ hg

noncomputable def generatorMap (n : Nat) :
    (GeneratorLabel n →₀ K) →ₗ[K] Form K n :=
  Finsupp.linearCombination K formGenerator

theorem generatorMap_surjective (n : Nat) :
    Function.Surjective (generatorMap (K := K) n) := by
  apply LinearMap.range_eq_top.mp
  rw [generatorMap, Finsupp.range_linearCombination, formGenerator_span]

/-- Only the tuple component moves; finite kind labels are fixed. -/
def generatorLabelEquiv {n : Nat} (e : Rat ≃o Rat) :
    GeneratorLabel n ≃ GeneratorLabel n where
  toFun g := ⟨g.1, tupleEquiv e g.2⟩
  invFun g := ⟨g.1, tupleEquiv e.symm g.2⟩
  left_inv g := by
    cases g with
    | mk k a =>
      exact congrArg (fun b : Tuple k.1.val => (⟨k, b⟩ : GeneratorLabel n))
        ((tupleEquiv e).symm_apply_apply a)
  right_inv g := by
    cases g with
    | mk k a =>
      exact congrArg (fun b : Tuple k.1.val => (⟨k, b⟩ : GeneratorLabel n))
        ((tupleEquiv e).apply_symm_apply a)

noncomputable def generatorAction {n : Nat} (e : Rat ≃o Rat) :
    (GeneratorLabel n →₀ K) ≃ₗ[K] (GeneratorLabel n →₀ K) :=
  Finsupp.domLCongr (generatorLabelEquiv e)

theorem generatorMap_action (n : Nat) (e : Rat ≃o Rat) (v : GeneratorLabel n →₀ K) :
    generatorMap n (generatorAction e v) = formAction e (generatorMap n v) := by
  have h : (generatorMap (K := K) n).comp (generatorAction e).toLinearMap =
      (formAction e).comp (generatorMap n) := by
    apply Finsupp.lhom_ext
    intro g c
    change generatorMap n ((Finsupp.domLCongr (generatorLabelEquiv e))
      (Finsupp.single g c)) = formAction e (generatorMap n (Finsupp.single g c))
    rw [Finsupp.domLCongr_single]
    simp only [generatorMap, Finsupp.linearCombination_single, map_smul]
    exact congrArg (fun f : Form K n => c • f) (indexedIndicator_action e g.2 g.1.2).symm
  exact LinearMap.congr_fun h v

theorem generatorKind_card (n : Nat) :
    Fintype.card (GeneratorKind n) =
      ∑ s : Fin (2*n+1), 3 ^ (s.val * n) := by
  have ho : Fintype.card Ordering = 3 := by decide
  simp [GeneratorKind, IndexedPattern, ho, pow_mul]

/-- A simple closed computable upper bound; the preceding theorem is exact. -/
theorem generatorKind_card_le (n : Nat) :
    Fintype.card (GeneratorKind n) ≤ (2*n+1) * 3 ^ ((2*n)*n) := by
  rw [generatorKind_card]
  calc
    (∑ s : Fin (2*n+1), 3 ^ (s.val*n)) ≤
        ∑ _s : Fin (2*n+1), 3 ^ ((2*n)*n) := by
      apply Finset.sum_le_sum
      intro s _
      apply Nat.pow_le_pow_right (by omega)
      exact Nat.mul_le_mul_right n (by omega)
    _ = _ := by simp

end RegisterAutomata.OrderedAtoms
