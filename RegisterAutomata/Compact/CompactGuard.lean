import RegisterAutomata.Compact.CompactCore
import RegisterAutomata.Dense.DenseModel

namespace RegisterAutomata.Compact

attribute [local instance] Dense.valueLT

def noConstants : Fin 0 → Rat := Fin.elim0
def pack {k : Nat} (anchor : Rat) (v : Fin k → Rat) : Fin (k+1) → Rat :=
  Fin.cases anchor v

def payloadTerm {k c : Nat} : Term k c → Term (k+1) 0
  | .input => .input
  | .old i => .old i.succ
  | .new i => .new i.succ
  | .constant _ => .old 0

def termTag {s k c : Nat} (ci : Fin c → Fin s) (inputTag : Tag s)
    (oldTags newTags : Fin k → Tag s) : Term k c → Tag s
  | .input => inputTag
  | .old i => oldTags i
  | .new i => newTags i
  | .constant j => .core (ci j)

def booleanGuard {k : Nat} (b : Bool) : Guard k 0 := if b then .truth else .neg .truth

def equalityGuard {s k : Nat} (a b : Tag s) (x y : Term k 0) : Guard k 0 :=
  match a,b with
  | .left, .left => .equal x y
  | .right, .right => .equal x y
  | .core i, .core j => booleanGuard (decide (i=j))
  | _,_ => .neg .truth

def lessGuard {s k : Nat} (a b : Tag s) (x y : Term k 0) : Guard k 0 :=
  match a,b with
  | .left, .left => .less x y
  | .right, .right => .less x y
  | .core i, .core j => booleanGuard (decide (i<j))
  | .left, .core _ => .truth
  | .left, .right => .truth
  | .core _, .right => .truth
  | _,_ => .neg .truth

def translate {s k c : Nat} (ci : Fin c → Fin s) (inputTag : Tag s)
    (oldTags newTags : Fin k → Tag s) : Guard k c → Guard (k+1) 0
  | .truth => .truth
  | .equal x y => equalityGuard (termTag ci inputTag oldTags newTags x)
      (termTag ci inputTag oldTags newTags y) (payloadTerm x) (payloadTerm y)
  | .less x y => lessGuard (termTag ci inputTag oldTags newTags x)
      (termTag ci inputTag oldTags newTags y) (payloadTerm x) (payloadTerm y)
  | .neg g => .neg (translate ci inputTag oldTags newTags g)
  | .conj g h => .conj (translate ci inputTag oldTags newTags g) (translate ci inputTag oldTags newTags h)

theorem equalityGuard_eval {s k : Nat} (a b : Tag s) (x y : Term k 0)
    (input : Rat) (old new : Fin k → Rat) :
    (equalityGuard a b x y).eval noConstants input old new ↔
      tagEqual a b (x.eval noConstants input old new) (y.eval noConstants input old new) := by
  cases a <;> cases b <;> simp [equalityGuard, booleanGuard, Guard.eval, tagEqual]
  split_ifs <;> simp_all [Guard.eval]

theorem lessGuard_eval {s k : Nat} (a b : Tag s) (x y : Term k 0)
    (input : Rat) (old new : Fin k → Rat) :
    (lessGuard a b x y).eval noConstants input old new ↔
      tagLess a b (x.eval noConstants input old new) (y.eval noConstants input old new) := by
  cases a <;> cases b <;> simp [lessGuard, booleanGuard, Guard.eval, tagLess]
  split_ifs <;> simp_all [Guard.eval]

theorem term_real {s k c : Nat} (l : Int) (anchor : Rat) (ci : Fin c → Fin s)
    (it : Tag s) (ot nt : Fin k → Tag s) (input : Rat) (old new : Fin k → Rat)
    (t : Term k c) :
    t.eval (fun j => (l : Rat) + (ci j).val) (realValue l anchor it input)
      (fun i => realValue l anchor (ot i) (old i)) (fun i => realValue l anchor (nt i) (new i)) =
    realValue l anchor (termTag ci it ot nt t)
      ((payloadTerm t).eval noConstants input (pack anchor old) (pack anchor new)) := by
  cases t <;> rfl

theorem term_canonical {s k c : Nat} (anchor : Rat) (ci : Fin c → Fin s)
    (it : Tag s) (ot nt : Fin k → Tag s) (input : Rat) (old new : Fin k → Rat)
    (hi : Canonical anchor it input) (ho : ∀ i, Canonical anchor (ot i) (old i))
    (hn : ∀ i, Canonical anchor (nt i) (new i)) (t : Term k c) :
    Canonical anchor (termTag ci it ot nt t)
      ((payloadTerm t).eval noConstants input (pack anchor old) (pack anchor new)) := by
  cases t with
  | input => exact hi
  | old i => exact ho i
  | new i => exact hn i
  | constant j => rfl

/-- All Boolean guards, including negation, on the full rational-core carrier. -/
theorem translate_eval_iff {s k c : Nat} (hs : 0 < s) (l : Int) (anchor : Rat)
    (ci : Fin c → Fin s) (it : Tag s) (ot nt : Fin k → Tag s)
    (input : Rat) (old new : Fin k → Rat)
    (hi : Canonical anchor it input) (ho : ∀ i, Canonical anchor (ot i) (old i))
    (hn : ∀ i, Canonical anchor (nt i) (new i)) (g : Guard k c) :
    g.eval (fun j => (l : Rat) + (ci j).val) (realValue l anchor it input)
      (fun i => realValue l anchor (ot i) (old i)) (fun i => realValue l anchor (nt i) (new i)) ↔
    (translate ci it ot nt g).eval noConstants input (pack anchor old) (pack anchor new) := by
  induction g with
  | truth => rfl
  | equal x y =>
      change _ ↔ (equalityGuard _ _ _ _).eval _ _ _ _
      rw [equalityGuard_eval, Guard.eval, term_real, term_real]
      exact real_eq_iff hs l anchor _ _ _ _
        (term_canonical anchor ci it ot nt input old new hi ho hn x)
        (term_canonical anchor ci it ot nt input old new hi ho hn y)
  | less x y =>
      change _ ↔ (lessGuard _ _ _ _).eval _ _ _ _
      rw [lessGuard_eval, Guard.eval, term_real, term_real]
      exact real_lt_iff hs l anchor _ _ _ _
        (term_canonical anchor ci it ot nt input old new hi ho hn x)
        (term_canonical anchor ci it ot nt input old new hi ho hn y)
  | neg g ih => exact not_congr ih
  | conj g h ihg ihh => exact and_congr ihg ihh

/-- Actual guard syntax for the canonical payload condition uses the OLD
anchor register, not a named rational constant. -/
def canonicalGuard {s k : Nat} (tag : Tag s) (t : Term (k+1) 0) : Guard (k+1) 0 :=
  match tag with
  | .left => .less t (.old 0)
  | .core _ => .equal t (.old 0)
  | .right => .less (.old 0) t

theorem canonicalGuard_eval {s k : Nat} (anchor : Rat) (tag : Tag s)
    (t : Term (k+1) 0) (input : Rat) (old new : Fin k → Rat) :
    (canonicalGuard tag t).eval noConstants input (pack anchor old) (pack anchor new) ↔
      Canonical anchor tag (t.eval noConstants input (pack anchor old) (pack anchor new)) := by
  cases tag <;> rfl

theorem translate_integer_iff {s k c : Nat} (hs : 0 < s) (l : Int) (anchor : Rat)
    (ci : Fin c → Fin s) (input : Int) (old new : Fin k → Int) (g : Guard k c) :
    g.eval (fun j => l + (ci j).val) input old new ↔
    (translate ci (integerTag l s input) (fun i => integerTag l s (old i))
      (fun i => integerTag l s (new i)) g).eval noConstants (integerPayload l s anchor input)
      (pack anchor (fun i => integerPayload l s anchor (old i)))
      (pack anchor (fun i => integerPayload l s anchor (new i))) := by
  have h := translate_eval_iff hs l anchor ci (integerTag l s input)
    (fun i => integerTag l s (old i)) (fun i => integerTag l s (new i))
    (integerPayload l s anchor input) (fun i => integerPayload l s anchor (old i))
    (fun i => integerPayload l s anchor (new i))
    (integer_encoding_correct l s anchor input).1
    (fun i => (integer_encoding_correct l s anchor (old i)).1)
    (fun i => (integer_encoding_correct l s anchor (new i)).1) g
  simp only [(integer_encoding_correct _ _ _ _).2] at h
  have hc := Guard.eval_map_iff (fun z : Int => (z : Rat))
    (by intro x y he; change (x : Rat) = (y : Rat) at he; exact_mod_cast he)
    (by intro x y; exact_mod_cast (Iff.rfl : x < y ↔ x < y))
    (fun j => l + (ci j).val) input old new g
  simp only [Function.comp_def, Int.cast_add, Int.cast_natCast] at hc
  exact hc.symm.trans h

/-- The identical zero-constant syntax also works in the actual dense model
with bottom, on canonical simulation configurations whose slots are real. -/
theorem translate_dense_iff {s k c : Nat} (hs : 0 < s) (l : Int) (anchor : Rat)
    (ci : Fin c → Fin s) (it : Tag s) (ot nt : Fin k → Tag s)
    (input : Rat) (old new : Fin k → Rat)
    (hi : Canonical anchor it input) (ho : ∀ i, Canonical anchor (ot i) (old i))
    (hn : ∀ i, Canonical anchor (nt i) (new i)) (g : Guard k c) :
    g.eval (fun j => (l : Rat) + (ci j).val) (realValue l anchor it input)
      (fun i => realValue l anchor (ot i) (old i)) (fun i => realValue l anchor (nt i) (new i)) ↔
    (translate ci it ot nt g).eval (fun j => some (noConstants j)) (some input)
      (fun i => some (pack anchor old i)) (fun i => some (pack anchor new i)) := by
  have hm := Guard.eval_map_iff (fun z : Rat => some z)
    (by intro x y h; exact Option.some.inj h) (by intro x y; rfl)
    noConstants input (pack anchor old) (pack anchor new) (translate ci it ot nt g)
  exact (translate_eval_iff hs l anchor ci it ot nt input old new hi ho hn g).trans hm.symm

theorem translate_named_integer_iff {s k c : Nat} (hs : 0 < s) (l : Int) (anchor : Rat)
    (ci : Fin c → Fin s) (cs : Fin c → Int) (hcs : ∀ j, cs j = l + (ci j).val)
    (input : Int) (old new : Fin k → Int) (g : Guard k c) :
    g.eval cs input old new ↔
    (translate ci (integerTag l s input) (fun i => integerTag l s (old i))
      (fun i => integerTag l s (new i)) g).eval noConstants (integerPayload l s anchor input)
      (pack anchor (fun i => integerPayload l s anchor (old i)))
      (pack anchor (fun i => integerPayload l s anchor (new i))) := by
  rw [show cs = (fun j => l + (ci j).val) from funext hcs]
  exact translate_integer_iff hs l anchor ci input old new g

end RegisterAutomata.Compact
