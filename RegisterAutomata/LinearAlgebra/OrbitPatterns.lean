import RegisterAutomata.LinearAlgebra.SupportedForms
import RegisterAutomata.Reduction.FiniteOrderExtension

namespace RegisterAutomata.OrderedAtoms

/-- Relative order/equality data with all named anchors. Internal tuple order
is already fixed by the strictly increasing Tuple subtype. -/
def SamePattern {n : Nat} (S : Finset Rat) (a b : Tuple n) : Prop :=
  ∀ i s, s ∈ S → cmp (a.val i) s = cmp (b.val i) s

theorem cmp_orderIso (e : Rat ≃o Rat) (x y : Rat) :
    cmp (e x) (e y) = cmp x y := by
  rcases lt_trichotomy x y with h | rfl | h
  · rw [(cmp_eq_lt_iff _ _).mpr (e.strictMono h), (cmp_eq_lt_iff _ _).mpr h]
  · simp only [cmp_self_eq_eq]
  · rw [(cmp_eq_gt_iff _ _).mpr (e.strictMono h), (cmp_eq_gt_iff _ _).mpr h]

theorem tuple_cmp {n : Nat} (a b : Tuple n) (i j : Fin n) :
    cmp (a.val i) (a.val j) = cmp (b.val i) (b.val j) := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [(cmp_eq_lt_iff _ _).mpr (a.property h), (cmp_eq_lt_iff _ _).mpr (b.property h)]
  · simp only [cmp_self_eq_eq]
  · rw [(cmp_eq_gt_iff _ _).mpr (a.property h), (cmp_eq_gt_iff _ _).mpr (b.property h)]

/-- The comparison pattern is a complete orbit invariant for the pointwise
stabilizer of a finite anchor set. The extension itself is proved, not assumed. -/
theorem samePattern_iff_exists {n : Nat} (S : Finset Rat) (a b : Tuple n) :
    SamePattern S a b ↔
      ∃ e : Rat ≃o Rat, FixesAtoms e S ∧ tupleEquiv e a = b := by
  classical
  constructor
  · intro h
    let diag : Finset (Rat × Rat) := S.image (fun s => (s,s))
    let graph : Finset (Rat × Rat) := Finset.univ.image (fun i => (a.val i,b.val i))
    have compatible : ∀ p ∈ diag ∪ graph, ∀ q ∈ diag ∪ graph,
        cmp p.1 q.1 = cmp p.2 q.2 := by
      intro p hp q hq
      rcases Finset.mem_union.mp hp with hp | hp <;>
        rcases Finset.mem_union.mp hq with hq | hq
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
        rfl
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
        exact cmp_eq_cmp_symm.mp (h j s hs)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hq
        exact h i s hs
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
        exact tuple_cmp a b i j
    obtain ⟨e, he⟩ := RegisterAutomata.partial_order_iso_extension
      (⟨diag ∪ graph, compatible⟩ : Order.PartialIso Rat Rat)
    refine ⟨e, ?_, ?_⟩
    · intro s hs
      exact he s s (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩))
    · apply Subtype.ext
      funext i
      exact he (a.val i) (b.val i)
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  · rintro ⟨e, he, hab⟩ i s hs
    have hi : e (a.val i) = b.val i := congrArg (fun t : Tuple n => t.val i) hab
    have hc := cmp_orderIso e (a.val i) s
    rw [hi, he s hs] at hc
    exact hc.symm

/-- Arbitrary functions supported by S are constant on each comparison fiber.
The codomain need not be a field, and functions need not have finite support. -/
theorem supportsForm_constant_on_pattern {K : Type*} {n : Nat}
    {S : Finset Rat} {f : Tuple n → K} (hf : SupportsForm S f)
    {a b : Tuple n} (hab : SamePattern S a b) : f a = f b := by
  obtain ⟨e, he, heab⟩ := (samePattern_iff_exists S a b).mp hab
  have h := hf e he a
  rw [heab] at h
  exact h.symm

theorem supportsForm_iff_pattern {K : Type*} {n : Nat}
    (S : Finset Rat) (f : Tuple n → K) :
    SupportsForm S f ↔ ∀ a b, SamePattern S a b → f a = f b := by
  constructor
  · intro hf a b h
    exact supportsForm_constant_on_pattern hf h
  · intro hf e he a
    exact (hf a (tupleEquiv e a) ((samePattern_iff_exists S a _).mpr ⟨e, he, rfl⟩)).symm

/-- A finite type of all comparison tables, including tables with no realizing tuple. -/
abbrev Pattern (n : Nat) (S : Finset Rat) := Fin n → S → Ordering

def pattern {n : Nat} (S : Finset Rat) (a : Tuple n) : Pattern n S :=
  fun i s => cmp (a.val i) s.val

theorem pattern_eq_iff {n : Nat} (S : Finset Rat) (a b : Tuple n) :
    pattern S a = pattern S b ↔ SamePattern S a b := by
  constructor
  · intro h i s hs
    exact congrFun (congrFun h i) ⟨s, hs⟩
  · intro h
    funext i s
    exact h i s.val s.property

noncomputable def patternCoefficient {K : Type*} [Zero K] {n : Nat}
    (S : Finset Rat) (f : Tuple n → K) (p : Pattern n S) : K := by
  classical
  exact if h : ∃ a : Tuple n, pattern S a = p then f (Classical.choose h) else 0

noncomputable def patternIndicator {K : Type*} [Zero K] [One K] {n : Nat}
    (S : Finset Rat) (p : Pattern n S) : Tuple n → K :=
  fun a => if pattern S a = p then 1 else 0

theorem patternCoefficient_realized {K : Type*} [Zero K] {n : Nat}
    {S : Finset Rat} {f : Tuple n → K} (hf : SupportsForm S f) (a : Tuple n) :
    patternCoefficient S f (pattern S a) = f a := by
  classical
  unfold patternCoefficient
  split_ifs with h
  · exact supportsForm_constant_on_pattern hf
      ((pattern_eq_iff S _ a).mp (Classical.choose_spec h))
  · exact False.elim (h ⟨a, rfl⟩)

theorem patternIndicator_supported {K : Type*} [Zero K] [One K] {n : Nat}
    (S : Finset Rat) (p : Pattern n S) : SupportsForm S (patternIndicator (K := K) S p) := by
  classical
  apply (supportsForm_iff_pattern S _).mpr
  intro a b h
  have hp := (pattern_eq_iff S a b).mpr h
  simp only [patternIndicator, hp]

/-- Finite indicator expansion for a fixed finite support. Unrealizable tables
have coefficient zero. No bound on the size of S is assumed or concluded. -/
theorem form_pattern_expansion {K : Type*} [Field K] {n : Nat}
    {S : Finset Rat} {f : Tuple n → K} (hf : SupportsForm S f) :
    f = ∑ p : Pattern n S, patternCoefficient S f p • patternIndicator S p := by
  classical
  funext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    f a = patternCoefficient S f (pattern S a) := (patternCoefficient_realized hf a).symm
    _ = ∑ p : Pattern n S, patternCoefficient S f p * patternIndicator S p a := by
      simp [patternIndicator]

end RegisterAutomata.OrderedAtoms
