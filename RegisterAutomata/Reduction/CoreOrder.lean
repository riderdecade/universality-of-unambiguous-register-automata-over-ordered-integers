import Mathlib.Data.Rat.Floor
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace RegisterAutomata

def CoreDomain (l h : Int) (q : Rat) : Prop :=
  q < l ∨ (h : Rat) < q ∨ ∃ z : Int, l <= z ∧ z <= h ∧ q = z

theorem int_mem_coreDomain (l h z : Int) : CoreDomain l h z := by
  by_cases hl : z < l
  · exact Or.inl (by exact_mod_cast hl)
  by_cases hh : h < z
  · exact Or.inr (Or.inl (by exact_mod_cast hh))
  exact Or.inr (Or.inr ⟨z, le_of_not_gt hl, le_of_not_gt hh, rfl⟩)

theorem coreDomain_between {l h : Int} {q : Rat}
    (hq : CoreDomain l h q) (hl : (l : Rat) <= q) (hh : q <= h) :
    ∃ z : Int, l <= z ∧ z <= h ∧ q = z := by
  rcases hq with hq | hq | hq
  · exact False.elim (not_lt_of_ge hl hq)
  · exact False.elim (not_lt_of_ge hh hq)
  · exact hq

/-- Tail dilation fixes the entire closed rational interval. -/
def tailDilation (l h n q : Rat) : Rat :=
  if q < l then l + n * (q - l)
  else if h < q then h + n * (q - h)
  else q

theorem tailDilation_fix {l h n q : Rat} (hl : l <= q) (hh : q <= h) :
    tailDilation l h n q = q := by
  simp [tailDilation, not_lt_of_ge hl, not_lt_of_ge hh]

theorem tailDilation_strictMono {l h n : Rat} (hlh : l <= h) (hn : 0 < n) :
    StrictMono (tailDilation l h n) := by
  intro x y hxy
  have hm : 0 < n * (y - x) := mul_pos hn (sub_pos.mpr hxy)
  unfold tailDilation
  split_ifs <;> nlinarith [mul_nonneg (le_of_lt hn) (sub_nonneg.mpr hlh)]

/-- A single positive integer clears all denominators in a finite set. -/
theorem finite_common_denominator (s : Finset Rat) :
    ∃ n : Int, 0 < n ∧ ∀ q ∈ s, ∃ z : Int, (n : Rat) * q = z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨n, hn, hns⟩ := ih
    refine ⟨n * (a.den : Int), mul_pos hn (by exact_mod_cast a.pos), ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · refine ⟨n * q.num, ?_⟩
      push_cast
      rw [mul_assoc, Rat.den_mul_eq_num]
    · obtain ⟨z, hz⟩ := hns q hq
      refine ⟨(a.den : Int) * z, ?_⟩
      push_cast
      calc
        (n : Rat) * a.den * q = a.den * ((n : Rat) * q) := by ring
        _ = a.den * z := by rw [hz]

theorem tailDilation_integral {l h n : Int} {q : Rat}
    (hq : CoreDomain l h q) (hz : ∃ z : Int, (n : Rat) * q = z) :
    ∃ z : Int, tailDilation l h n q = z := by
  obtain ⟨z, hz⟩ := hz
  unfold tailDilation
  split_ifs with hl hh
  · refine ⟨l + z - n * l, ?_⟩
    push_cast
    nlinarith [hz]
  · refine ⟨h + z - n * h, ?_⟩
    push_cast
    nlinarith [hz]
  · obtain ⟨w, _, _, hw⟩ := coreDomain_between hq (le_of_not_gt hl) (le_of_not_gt hh)
    exact ⟨w, hw⟩

/-- Finite age embedding: all finite pattern values become integers;
    all points of the closed core interval are fixed. -/
theorem finite_pattern_embedding {l h : Int} (hlh : l <= h)
    (s : Finset Rat) (hs : ∀ q ∈ s, CoreDomain l h q) :
    ∃ f : Rat → Rat, StrictMono f ∧
      (∀ q : Rat, (l : Rat) <= q → q <= h → f q = q) ∧
      (∀ q ∈ s, ∃ z : Int, f q = z) := by
  obtain ⟨n, hn, hns⟩ := finite_common_denominator s
  refine ⟨tailDilation l h n,
    tailDilation_strictMono (by exact_mod_cast hlh) (by exact_mod_cast hn), ?_, ?_⟩
  · intro q hl hh
    exact tailDilation_fix hl hh
  · intro q hq
    exact tailDilation_integral (hs q hq) (hns q hq)

/-- A rational piecewise-linear perturbation supported in (x-e,x+e). -/
def bump (x e t : Rat) : Rat :=
  if t <= x - e then t
  else if t <= x then x - e + (t - (x - e)) / 2
  else if t <= x + e then x + e + 3 * (t - (x + e)) / 2
  else t

def bumpInv (x e t : Rat) : Rat :=
  if t <= x - e then t
  else if t <= x - e / 2 then x - e + 2 * (t - (x - e))
  else if t <= x + e then x + e + 2 * (t - (x + e)) / 3
  else t

theorem bump_strictMono (x : Rat) {e : Rat} (he : 0 < e) :
    StrictMono (bump x e) := by
  intro u v huv
  unfold bump
  split_ifs <;> linarith

theorem bumpInv_bump (x : Rat) {e : Rat} (he : 0 < e) (t : Rat) :
    bumpInv x e (bump x e t) = t := by
  unfold bumpInv bump
  split_ifs <;> linarith

theorem bump_bumpInv (x : Rat) {e : Rat} (he : 0 < e) (t : Rat) :
    bump x e (bumpInv x e t) = t := by
  unfold bumpInv bump
  split_ifs <;> linarith

def bumpOrderIso (x : Rat) {e : Rat} (he : 0 < e) : Rat ≃o Rat where
  toFun := bump x e
  invFun := bumpInv x e
  left_inv := bumpInv_bump x he
  right_inv := bump_bumpInv x he
  map_rel_iff' := (bump_strictMono x he).le_iff_le

theorem bump_fixed_outside {x e t : Rat} (he : 0 < e)
    (ht : t <= x - e ∨ x + e <= t) : bump x e t = t := by
  unfold bump
  rcases ht with ht | ht <;> split_ifs <;> linarith

theorem bump_moves (x : Rat) {e : Rat} (he : 0 < e) : bump x e x ≠ x := by
  unfold bump
  split_ifs <;> linarith

/-- Every point outside a finite set has a positive symmetric anchor-free gap. -/
theorem finite_anchor_gap (s : Finset Rat) (x : Rat) (hx : x ∉ s) :
    ∃ e : Rat, 0 < e ∧ ∀ a ∈ s, a <= x - e ∨ x + e <= a := by
  classical
  revert hx
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨1, by norm_num, by simp⟩
  | @insert a s ha ih =>
    intro hx
    have hxa : x ≠ a := fun h => hx (by simp [h])
    have hxs : x ∉ s := fun h => hx (Finset.mem_insert_of_mem h)
    obtain ⟨e, he, hegap⟩ := ih hxs
    rcases lt_or_gt_of_ne hxa with hxa | hax
    · refine ⟨min e ((a - x) / 2), lt_min he (by linarith), ?_⟩
      intro z hz
      have hmin1 := min_le_left e ((a - x) / 2)
      have hmin2 := min_le_right e ((a - x) / 2)
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Or.inr (by linarith)
      · rcases hegap z hz with hz | hz
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
    · refine ⟨min e ((x - a) / 2), lt_min he (by linarith), ?_⟩
      intro z hz
      have hmin1 := min_le_left e ((x - a) / 2)
      have hmin2 := min_le_right e ((x - a) / 2)
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Or.inl (by linarith)
      · rcases hegap z hz with hz | hz
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)

/-- An order automorphism fixing the closed core preserves precisely CoreDomain. -/
theorem coreDomain_map {l h : Int} (hlh : l <= h) (f : Rat ≃o Rat)
    (hf : ∀ q : Rat, (l : Rat) <= q → q <= h → f q = q)
    {q : Rat} (hq : CoreDomain l h q) : CoreDomain l h (f q) := by
  have hl : f (l : Rat) = l := hf l le_rfl (by exact_mod_cast hlh)
  have hh : f (h : Rat) = h := hf h (by exact_mod_cast hlh) le_rfl
  rcases hq with hq | hq | ⟨z, hzl, hzh, rfl⟩
  · exact Or.inl (by simpa only [hl] using f.strictMono hq)
  · exact Or.inr (Or.inl (by simpa only [hh] using f.strictMono hq))
  · exact Or.inr (Or.inr ⟨z, hzl, hzh,
      hf z (by exact_mod_cast hzl) (by exact_mod_cast hzh)⟩)

theorem coreDomain_map_iff {l h : Int} (hlh : l <= h) (f : Rat ≃o Rat)
    (hf : ∀ q : Rat, (l : Rat) <= q → q <= h → f q = q) (q : Rat) :
    CoreDomain l h (f q) ↔ CoreDomain l h q := by
  constructor
  · intro hq
    have hinv : ∀ t : Rat, (l : Rat) <= t → t <= h → f.symm t = t := by
      intro t ht1 ht2
      exact f.symm_apply_eq.mpr (hf t ht1 ht2).symm
    simpa using coreDomain_map hlh f.symm hinv hq
  · exact coreDomain_map hlh f hf

/-- Any unanchored point in either dense tail can be moved while all finite
    anchors and the entire closed core are fixed. The map preserves D in both directions. -/
theorem dense_tail_automorphism {l h : Int} (hlh : l <= h)
    (s : Finset Rat) (x : Rat) (hx : x ∉ s)
    (hxt : x < (l : Rat) ∨ (h : Rat) < x) :
    ∃ f : Rat ≃o Rat,
      (∀ q ∈ s, f q = q) ∧
      (∀ q : Rat, (l : Rat) <= q → q <= h → f q = q) ∧
      f x ≠ x ∧ (∀ q, CoreDomain l h (f q) ↔ CoreDomain l h q) := by
  classical
  have hlhr : (l : Rat) <= h := by exact_mod_cast hlh
  have hxl : x ≠ (l : Rat) := by rcases hxt with ht | ht <;> linarith
  have hxh : x ≠ (h : Rat) := by rcases hxt with ht | ht <;> linarith
  have hxs : x ∉ insert (l : Rat) (insert (h : Rat) s) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hxl, hxh, hx⟩
  obtain ⟨e, he, hgap⟩ := finite_anchor_gap _ x hxs
  have hfix : ∀ q : Rat, (l : Rat) <= q → q <= h → bump x e q = q := by
    intro q hql hqh
    apply bump_fixed_outside he
    rcases hxt with ht | ht
    · have hg := hgap l (by simp)
      exact Or.inr (by rcases hg with hg | hg <;> linarith)
    · have hg := hgap h (by simp)
      exact Or.inl (by rcases hg with hg | hg <;> linarith)
  refine ⟨bumpOrderIso x he, ?_, hfix, bump_moves x he, ?_⟩
  · intro q hq
    exact bump_fixed_outside he (hgap q (by simp [hq]))
  · exact coreDomain_map_iff hlh (bumpOrderIso x he) hfix

def tailCompression (l h n q : Rat) : Rat :=
  if q < l then l + (q - l) / n
  else if h < q then h + (q - h) / n
  else q

theorem tailDilation_compression {l h n : Rat} (hlh : l <= h) (hn : 0 < n)
    (q : Rat) : tailDilation l h n (tailCompression l h n q) = q := by
  unfold tailCompression
  split_ifs with hl hh
  · have hq : l + (q - l) / n < l := by
      have : (q - l) / n < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hl) hn
      linarith
    rw [tailDilation, if_pos hq]
    field_simp
    ring
  · have hq : h < h + (q - h) / n := by
      have : 0 < (q - h) / n := div_pos (sub_pos.mpr hh) hn
      linarith
    rw [tailDilation, if_neg (by linarith), if_pos hq]
    field_simp
    ring
  · exact tailDilation_fix (le_of_not_gt hl) (le_of_not_gt hh)

def tailDilationOrderIso {l h n : Rat} (hlh : l <= h) (hn : 0 < n) : Rat ≃o Rat :=
  StrictMono.orderIsoOfRightInverse (tailDilation l h n)
    (tailDilation_strictMono hlh hn) (tailCompression l h n)
    (tailDilation_compression hlh hn)

/-- Stronger finite-pattern form: the integer realization is obtained by a
    bijective order automorphism of D, so any additional finite integer values
    may also be transported back to D by its inverse. -/
theorem finite_pattern_automorphism {l h : Int} (hlh : l <= h)
    (s : Finset Rat) (hs : ∀ q ∈ s, CoreDomain l h q) :
    ∃ f : Rat ≃o Rat,
      (∀ q : Rat, (l : Rat) <= q → q <= h → f q = q) ∧
      (∀ q ∈ s, ∃ z : Int, f q = z) ∧
      (∀ q, CoreDomain l h (f q) ↔ CoreDomain l h q) := by
  obtain ⟨n, hn, hns⟩ := finite_common_denominator s
  let f := tailDilationOrderIso (l := (l : Rat)) (h := (h : Rat)) (n := (n : Rat))
    (by exact_mod_cast hlh) (by exact_mod_cast hn)
  have hf : ∀ q : Rat, (l : Rat) <= q → q <= h → f q = q := by
    intro q hq1 hq2
    exact tailDilation_fix hq1 hq2
  refine ⟨f, hf, ?_, coreDomain_map_iff hlh f hf⟩
  intro q hq
  exact tailDilation_integral (hs q hq) (hns q hq)

/-- Restriction of a preserving rational automorphism to the actual data domain. -/
def coreSubtypeOrderIso {l h : Int} (f : Rat ≃o Rat)
    (hf : ∀ q, CoreDomain l h (f q) ↔ CoreDomain l h q) :
    {q : Rat // CoreDomain l h q} ≃o {q : Rat // CoreDomain l h q} where
  toFun q := ⟨f q, (hf q).mpr q.property⟩
  invFun q := ⟨f.symm q, (hf (f.symm q)).mp (by simpa using q.property)⟩
  left_inv q := Subtype.ext (f.symm_apply_apply q)
  right_inv q := Subtype.ext (f.apply_symm_apply q)
  map_rel_iff' := f.le_iff_le

end RegisterAutomata
