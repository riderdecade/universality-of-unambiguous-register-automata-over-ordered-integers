import RegisterAutomata.Reduction.CoreOrder

namespace RegisterAutomata.Compact

inductive Tag (s : Nat) where
  | left
  | core (i : Fin s)
  | right
  deriving DecidableEq

def tagNumber {s : Nat} : Tag s → Fin (s+2)
  | .left => ⟨0, by omega⟩
  | .core i => ⟨i.val+1, by omega⟩
  | .right => ⟨s+1, by omega⟩

def tagOfNumber {s : Nat} (j : Fin (s+2)) : Tag s :=
  if h0 : j.val = 0 then .left
  else if hr : j.val = s+1 then .right
  else .core ⟨j.val-1, by omega⟩

def tagEquiv (s : Nat) : Tag s ≃ Fin (s+2) where
  toFun := tagNumber
  invFun := tagOfNumber
  left_inv a := by
    cases a with
    | left => simp [tagNumber, tagOfNumber]
    | right => simp [tagNumber, tagOfNumber]
    | core i => simp [tagNumber, tagOfNumber, show i.val ≠ s by omega]
  right_inv j := by
    apply Fin.ext
    unfold tagOfNumber
    split_ifs <;> simp only [tagNumber] <;> omega

def Canonical {s : Nat} (anchor : Rat) : Tag s → Rat → Prop
  | .left, x => x < anchor
  | .core _, x => x = anchor
  | .right, x => anchor < x

def upper (l : Int) (s : Nat) : Int := l + s - 1

/-- Decoding is into rational tails, never a rounding map into integers. -/
def realValue {s : Nat} (l : Int) (anchor : Rat) : Tag s → Rat → Rat
  | .left, x => (l : Rat) + x - anchor
  | .core i, _ => (l : Rat) + i.val
  | .right, x => (upper l s : Rat) + x - anchor

def tagEqual {s : Nat} : Tag s → Tag s → Rat → Rat → Prop
  | .left, .left, x, y => x = y
  | .right, .right, x, y => x = y
  | .core i, .core j, _, _ => i = j
  | _, _, _, _ => False

def tagLess {s : Nat} : Tag s → Tag s → Rat → Rat → Prop
  | .left, .left, x, y => x < y
  | .right, .right, x, y => x < y
  | .core i, .core j, _, _ => i < j
  | .left, .core _, _, _ => True
  | .left, .right, _, _ => True
  | .core _, .right, _, _ => True
  | _, _, _, _ => False

theorem core_bounds {s : Nat} (l : Int) (anchor x : Rat) (i : Fin s) :
    (l : Rat) ≤ realValue l anchor (.core i) x ∧
      realValue l anchor (.core i) x ≤ (upper l s : Rat) := by
  have hi : (i.val : Rat) + 1 ≤ s := by exact_mod_cast i.isLt
  have hi0 : (0 : Rat) ≤ i.val := Nat.cast_nonneg _
  simp only [realValue, upper, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
  constructor <;> linarith

theorem upper_ge {s : Nat} (hs : 0 < s) (l : Int) : (l : Rat) ≤ upper l s := by
  have h : (1 : Rat) ≤ s := by exact_mod_cast hs
  simp only [upper, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
  linarith

theorem real_lt_iff {s : Nat} (hs : 0 < s) (l : Int) (anchor : Rat)
    (a b : Tag s) (x y : Rat) (hx : Canonical anchor a x) (hy : Canonical anchor b y) :
    realValue l anchor a x < realValue l anchor b y ↔ tagLess a b x y := by
  have hul := upper_ge hs l
  cases a with
  | left =>
      cases b with
      | left => simp [realValue, tagLess]
      | core j =>
          have hj := (core_bounds l anchor y j).1
          simp only [Canonical] at hx
          simp only [tagLess, iff_true]
          simp only [realValue] at *
          linarith
      | right =>
          simp only [Canonical] at hx hy
          simp only [realValue, tagLess, iff_true]
          linarith
  | core i =>
      obtain ⟨hi0, hi1⟩ := core_bounds l anchor x i
      cases b with
      | left =>
          simp only [Canonical] at hy
          simp only [realValue, tagLess, iff_false, not_lt]
          simp only [realValue] at hi0
          linarith
      | core j => simp [realValue, tagLess, Fin.lt_def]
      | right =>
          simp only [Canonical] at hy
          simp only [realValue, tagLess, iff_true]
          simp only [realValue] at hi1
          linarith
  | right =>
      cases b with
      | left =>
          simp only [Canonical] at hx hy
          simp only [realValue, tagLess, iff_false, not_lt]
          linarith
      | core j =>
          have hj := (core_bounds l anchor y j).2
          simp only [Canonical] at hx
          simp only [realValue, tagLess, iff_false, not_lt]
          simp only [realValue] at hj
          linarith
      | right => simp [realValue, tagLess]

theorem real_eq_iff {s : Nat} (hs : 0 < s) (l : Int) (anchor : Rat)
    (a b : Tag s) (x y : Rat) (hx : Canonical anchor a x) (hy : Canonical anchor b y) :
    realValue l anchor a x = realValue l anchor b y ↔ tagEqual a b x y := by
  rw [le_antisymm_iff, ← not_lt, ← not_lt,
    real_lt_iff hs l anchor b a y x hy hx, real_lt_iff hs l anchor a b x y hx hy]
  cases a <;> cases b <;> simp [tagLess, tagEqual, le_antisymm_iff, ← not_lt]
  simp only [Fin.le_def, Fin.ext_iff]
  omega

theorem canonical_injective {s : Nat} (hs : 0 < s) (l : Int) (anchor : Rat)
    (a b : Tag s) (x y : Rat) (hx : Canonical anchor a x) (hy : Canonical anchor b y)
    (h : realValue l anchor a x = realValue l anchor b y) : a = b ∧ x = y := by
  have he := (real_eq_iff hs l anchor a b x y hx hy).mp h
  cases a <;> cases b <;> simp only [tagEqual] at he
  all_goals simp_all [Canonical]

theorem real_mem_coreDomain {s : Nat} (l : Int) (anchor : Rat) (a : Tag s) (x : Rat)
    (hx : Canonical anchor a x) : CoreDomain l (upper l s) (realValue l anchor a x) := by
  cases a with
  | left => exact Or.inl (by simp only [Canonical] at hx; dsimp [realValue]; linarith)
  | right => exact Or.inr (Or.inl (by simp only [Canonical] at hx; dsimp [realValue]; linarith))
  | core i =>
      refine Or.inr (Or.inr ⟨l + i.val, ?_, ?_, ?_⟩)
      · omega
      · have := i.isLt; unfold upper; omega
      · simp [realValue]

/-- Every point in the rational finite-core domain has a canonical code. -/
theorem canonical_surjective {s : Nat} (_hs : 0 < s) (l : Int) (anchor z : Rat)
    (hz : CoreDomain l (upper l s) z) :
    ∃ a : Tag s, ∃ x : Rat, Canonical anchor a x ∧ realValue l anchor a x = z := by
  rcases hz with hz | hz | ⟨v, hv0, hv1, rfl⟩
  · refine ⟨.left, anchor + z - l, ?_, ?_⟩
    · dsimp [Canonical]; linarith
    · dsimp [realValue]; ring
  · refine ⟨.right, anchor + z - upper l s, ?_, ?_⟩
    · dsimp [Canonical]; linarith
    · dsimp [realValue]; ring
  · let i : Fin s := ⟨(v-l).toNat, by unfold upper at hv1; omega⟩
    have hi : (i.val : Int) = v-l := Int.toNat_of_nonneg (by omega)
    refine ⟨.core i, anchor, rfl, ?_⟩
    simp only [realValue]
    exact_mod_cast (show l + (i.val : Int) = v by omega)

/-- In particular every actual integer, including every gap point between
named constants, has a code. This is not a surjection onto integer tails. -/
theorem integer_representation {s : Nat} (hs : 0 < s) (l : Int) (anchor : Rat) (z : Int) :
    ∃ a : Tag s, ∃ x : Rat, Canonical anchor a x ∧ realValue l anchor a x = z :=
  canonical_surjective hs l anchor z (int_mem_coreDomain l (upper l s) z)

def integerTag (l : Int) (s : Nat) (z : Int) : Tag s :=
  if hl : z < l then .left
  else if hh : upper l s < z then .right
  else .core ⟨(z-l).toNat, by unfold upper at hh; omega⟩

def integerPayload (l : Int) (s : Nat) (anchor : Rat) (z : Int) : Rat :=
  if z < l then anchor + z - l
  else if upper l s < z then anchor + z - upper l s
  else anchor

theorem integer_encoding_correct (l : Int) (s : Nat) (anchor : Rat) (z : Int) :
    Canonical anchor (integerTag l s z) (integerPayload l s anchor z) ∧
      realValue l anchor (integerTag l s z) (integerPayload l s anchor z) = z := by
  unfold integerTag integerPayload
  split_ifs with hl hh
  · have h : (z : Rat) < l := by exact_mod_cast hl
    constructor
    · dsimp [Canonical]; linarith
    · dsimp [realValue]; ring
  · have h : (upper l s : Rat) < z := by exact_mod_cast hh
    constructor
    · dsimp [Canonical]; linarith
    · dsimp [realValue]; ring
  · have hz : ((z-l).toNat : Int) = z-l := Int.toNat_of_nonneg (by omega)
    refine ⟨rfl, ?_⟩
    simp only [realValue]
    exact_mod_cast (show l + ((z-l).toNat : Int) = z by omega)

end RegisterAutomata.Compact
