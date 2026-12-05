import RegisterAutomata.LinearAlgebra.SupportedForms
import Mathlib.Data.Finset.Max
import Mathlib.Order.Compare

namespace RegisterAutomata.OrderedAtoms

/-- The comparison type of one point against any finite set is determined by
    at most two of its nearest anchors. This is an actual uniform reduction,
    not a bound on the size of the original support set. -/
theorem two_anchors (S : Finset Rat) (t : Rat) :
    ∃ T : Finset Rat, T ⊆ S ∧ T.card ≤ 2 ∧
      ∀ b : Rat, (∀ x ∈ T, cmp t x = cmp b x) ↔ (∀ x ∈ S, cmp t x = cmp b x) := by
  classical
  by_cases ht : t ∈ S
  · refine ⟨{t}, Finset.singleton_subset_iff.mpr ht, by simp, ?_⟩
    intro b
    constructor
    · intro he x hx
      have hbt : b = t := (eq_iff_eq_of_cmp_eq_cmp (he t (by simp))).mp rfl
      rw [hbt]
    · intro he x hx
      exact he x ((Finset.singleton_subset_iff.mpr ht) hx)
  let lower := S.filter (fun x => x < t)
  let upper := S.filter (fun x => t < x)
  let lo : Finset Rat := if h : lower.Nonempty then {lower.max' h} else ∅
  let hi : Finset Rat := if h : upper.Nonempty then {upper.min' h} else ∅
  have hloSub : lo ⊆ S := by
    intro x hx
    by_cases h : lower.Nonempty
    · have he : x = lower.max' h := by simpa [lo, h] using hx
      rw [he]
      exact (Finset.mem_filter.mp (Finset.max'_mem lower h)).1
    · simp [lo, h] at hx
  have hhiSub : hi ⊆ S := by
    intro x hx
    by_cases h : upper.Nonempty
    · have he : x = upper.min' h := by simpa [hi, h] using hx
      rw [he]
      exact (Finset.mem_filter.mp (Finset.min'_mem upper h)).1
    · simp [hi, h] at hx
  have hloCard : lo.card ≤ 1 := by
    unfold lo
    split_ifs <;> simp
  have hhiCard : hi.card ≤ 1 := by
    unfold hi
    split_ifs <;> simp
  have hsub : lo ∪ hi ⊆ S := Finset.union_subset hloSub hhiSub
  refine ⟨lo ∪ hi, hsub, (Finset.card_union_le lo hi).trans ?_, ?_⟩
  · omega
  intro b
  constructor
  · intro he x hx
    rcases lt_trichotomy t x with htx | htx | hxt
    · have hxU : x ∈ upper := Finset.mem_filter.mpr ⟨hx, htx⟩
      have hU : upper.Nonempty := ⟨x, hxU⟩
      let u := upper.min' hU
      have huT : u ∈ lo ∪ hi := Finset.mem_union_right lo (by simp [hi, hU, u])
      have htu : t < u := (Finset.mem_filter.mp (Finset.min'_mem upper hU)).2
      have hux : u ≤ x := Finset.min'_le upper x hxU
      have hbu : b < u := (lt_iff_lt_of_cmp_eq_cmp (he u huT)).mp htu
      rw [(cmp_eq_lt_iff t x).mpr htx, (cmp_eq_lt_iff b x).mpr (hbu.trans_le hux)]
    · exact False.elim (ht (htx.symm ▸ hx))
    · have hxL : x ∈ lower := Finset.mem_filter.mpr ⟨hx, hxt⟩
      have hL : lower.Nonempty := ⟨x, hxL⟩
      let l := lower.max' hL
      have hlT : l ∈ lo ∪ hi := Finset.mem_union_left hi (by simp [lo, hL, l])
      have hlt : l < t := (Finset.mem_filter.mp (Finset.max'_mem lower hL)).2
      have hxl : x ≤ l := Finset.le_max' lower x hxL
      have hlb : l < b := (cmp_eq_gt_iff b l).mp
        ((he l hlT).symm.trans ((cmp_eq_gt_iff t l).mpr hlt))
      rw [(cmp_eq_gt_iff t x).mpr hxt, (cmp_eq_gt_iff b x).mpr (hxl.trans_lt hlb)]
  · intro he x hx
    exact he x (hsub hx)

/-- Every tuple orbit cell has a determining anchor subset of size at most
    twice the tuple size, independently of the original support size. -/
theorem tuple_anchor_reduction {n : Nat} (S : Finset Rat) (a : Tuple n) :
    ∃ T : Finset Rat, T ⊆ S ∧ T.card ≤ 2 * n ∧
      ∀ b : Tuple n,
        (∀ i, ∀ x ∈ T, cmp (a.val i) x = cmp (b.val i) x) ↔
        (∀ i, ∀ x ∈ S, cmp (a.val i) x = cmp (b.val i) x) := by
  classical
  choose T hsub hcard he using fun i : Fin n => two_anchors S (a.val i)
  let U := Finset.univ.biUnion T
  have hUS : U ⊆ S := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact hsub i hi
  refine ⟨U, hUS, ?_, ?_⟩
  · calc
      U.card ≤ ∑ i : Fin n, (T i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin n, 2 := Finset.sum_le_sum (fun i _ => hcard i)
      _ = 2 * n := by simp [Nat.mul_comm]
  · intro b
    constructor
    · intro h i
      apply (he i (b.val i)).mp
      intro x hx
      exact h i x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    · intro h i x hx
      exact h i x (hUS hx)

end RegisterAutomata.OrderedAtoms
