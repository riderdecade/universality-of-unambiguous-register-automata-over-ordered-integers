import RegisterAutomata.Compact.CompactGuard

namespace RegisterAutomata.Compact
attribute [local instance] Dense.valueLT

def packSome {k : Nat} (anchor : Rat) (p : Fin k → Rat) : Fin (k+1) → Dense.Value :=
  fun i => some (pack anchor p i)

theorem packed_eval_iff {k : Nat} (anchor input : Rat) (old new : Fin k → Rat)
    (g : Guard (k+1) 0) :
    g.eval Dense.noConstants (some input) (packSome anchor old) (packSome anchor new) ↔
      g.eval noConstants input (pack anchor old) (pack anchor new) := by
  have ht (t : Term (k+1) 0) :
      t.eval Dense.noConstants (some input) (packSome anchor old) (packSome anchor new) =
        some (t.eval noConstants input (pack anchor old) (pack anchor new)) := by
    cases t with
    | input => rfl
    | old i => rfl
    | new i => rfl
    | constant j => exact Fin.elim0 j
  induction g with
  | truth => rfl
  | equal x y => simp only [Guard.eval, ht, Option.some.injEq]
  | less x y => simp only [Guard.eval, ht]; rfl
  | neg g ih => exact not_congr ih
  | conj g h ihg ihh => exact and_congr ihg ihh

def allConditions {n k : Nat} (f : Fin n → Guard k 0) : Guard k 0 :=
  (List.ofFn f).foldr Guard.conj Guard.truth

theorem allConditions_eval {n k : Nat} (f : Fin n → Guard k 0) (input : Dense.Value)
    (old new : Fin k → Dense.Value) :
    (allConditions f).eval Dense.noConstants input old new ↔
      ∀ i, (f i).eval Dense.noConstants input old new := by
  have h (gs : List (Guard k 0)) :
      (gs.foldr Guard.conj Guard.truth).eval Dense.noConstants input old new ↔
        ∀ g ∈ gs, g.eval Dense.noConstants input old new := by
    induction gs with
    | nil => simp [Guard.eval]
    | cons g gs ih => simp [Guard.eval, ih]
  simp [allConditions, h]

theorem canonicalCondition_eval {s k : Nat} (anchor : Rat) (tag : Tag s)
    (t : Term (k+1) 0) (input : Dense.Value) (old new : Fin (k+1) → Dense.Value)
    (ha : old 0 = some anchor) :
    (canonicalGuard tag t).eval Dense.noConstants input old new ↔
      ∃ x : Rat, t.eval Dense.noConstants input old new = some x ∧ Canonical anchor tag x := by
  have he : (Term.old (0 : Fin (k+1))).eval Dense.noConstants input old new = old 0 := rfl
  cases tag <;> simp only [canonicalGuard, Guard.eval, he, ha] <;>
    cases t.eval Dense.noConstants input old new <;> simp [Canonical, LT.lt]

/-- A real input passing its domain test forces the old anchor to be real. -/
theorem inputCondition_eval {s k : Nat} (tag : Tag s) (input : Rat)
    (old new : Fin (k+1) → Dense.Value) :
    (canonicalGuard tag (.input : Term (k+1) 0)).eval Dense.noConstants (some input) old new ↔
      ∃ anchor : Rat, old 0 = some anchor ∧ Canonical anchor tag input := by
  cases ha : old 0 <;> cases tag <;>
    simp [canonicalGuard, Guard.eval, Term.eval, ha, Canonical, LT.lt]

theorem packSome_exists {s k : Nat} (anchor : Rat) (tags : Fin k → Tag s)
    (v : Fin (k+1) → Dense.Value) (ha : v 0 = some anchor)
    (hw : ∀ i, ∃ x : Rat, v i.succ = some x ∧ Canonical anchor (tags i) x) :
    ∃ p : Fin k → Rat, v = packSome anchor p ∧ ∀ i, Canonical anchor (tags i) (p i) := by
  choose p hp hc using hw
  refine ⟨p, ?_, hc⟩
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ha
  · exact hp j

def simulationGuard {s k c : Nat} (ci : Fin c → Fin s) (it : Tag s)
    (ot nt : Fin k → Tag s) (g : Guard k c) : Guard (k+1) 0 :=
  .conj (.equal (.new 0) (.old 0))
    (.conj (canonicalGuard it .input)
      (.conj (allConditions (fun i => canonicalGuard (ot i) (.old i.succ)))
        (.conj (allConditions (fun i => canonicalGuard (nt i) (.new i.succ)))
          (translate ci it ot nt g))))

theorem simulationGuard_parts {s k c : Nat} (ci : Fin c → Fin s) (it : Tag s)
    (ot nt : Fin k → Tag s) (g : Guard k c) (input : Rat)
    (old new : Fin (k+1) → Dense.Value) :
    (simulationGuard ci it ot nt g).eval Dense.noConstants (some input) old new ↔
    new 0 = old 0 ∧
    (canonicalGuard it (.input : Term (k+1) 0)).eval Dense.noConstants (some input) old new ∧
    (∀ i, (canonicalGuard (ot i) (.old i.succ : Term (k+1) 0)).eval Dense.noConstants (some input) old new) ∧
    (∀ i, (canonicalGuard (nt i) (.new i.succ : Term (k+1) 0)).eval Dense.noConstants (some input) old new) ∧
    (translate ci it ot nt g).eval Dense.noConstants (some input) old new := by
  simp only [simulationGuard, Guard.eval, Term.eval, allConditions_eval]

theorem simulationGuard_normalized {s k c : Nat} (hs : 0 < s) (l : Int) (anchor : Rat)
    (ci : Fin c → Fin s) (it : Tag s) (ot nt : Fin k → Tag s) (g : Guard k c)
    (input : Rat) (old new : Fin k → Rat) :
    (simulationGuard ci it ot nt g).eval Dense.noConstants (some input)
      (packSome anchor old) (packSome anchor new) ↔
    Canonical anchor it input ∧ (∀ i, Canonical anchor (ot i) (old i)) ∧
      (∀ i, Canonical anchor (nt i) (new i)) ∧
      g.eval (fun j => (l : Rat)+(ci j).val) (realValue l anchor it input)
        (fun i => realValue l anchor (ot i) (old i))
        (fun i => realValue l anchor (nt i) (new i)) := by
  rw [simulationGuard_parts]
  simp only [canonicalCondition_eval anchor _ _ (some input)
    (packSome anchor old) (packSome anchor new) (by rfl), Term.eval,
    packSome, pack, Fin.cases_zero, Fin.cases_succ, Option.some.injEq,
    exists_eq_left', true_and]
  rw [packed_eval_iff]
  constructor
  · rintro ⟨hi, ho, hn, hg⟩
    refine ⟨hi, ho, hn, ?_⟩
    exact (translate_eval_iff hs l anchor ci it ot nt input old new hi ho hn g).mpr hg
  · rintro ⟨hi, ho, hn, hg⟩
    refine ⟨hi, ho, hn, ?_⟩
    exact (translate_eval_iff hs l anchor ci it ot nt input old new hi ho hn g).mp hg

/-- Full reverse direction: no canonicality assumption on either valuation.
All actual guessed payloads, including bottom, are quantified here. -/
theorem simulationGuard_iff {s k c : Nat} (hs : 0 < s) (l : Int)
    (ci : Fin c → Fin s) (it : Tag s) (ot nt : Fin k → Tag s) (g : Guard k c)
    (input : Rat) (old new : Fin (k+1) → Dense.Value) :
    (simulationGuard ci it ot nt g).eval Dense.noConstants (some input) old new ↔
    ∃ anchor : Rat, ∃ p r : Fin k → Rat,
      old = packSome anchor p ∧ new = packSome anchor r ∧
      Canonical anchor it input ∧ (∀ i, Canonical anchor (ot i) (p i)) ∧
      (∀ i, Canonical anchor (nt i) (r i)) ∧
      g.eval (fun j => (l : Rat)+(ci j).val) (realValue l anchor it input)
        (fun i => realValue l anchor (ot i) (p i))
        (fun i => realValue l anchor (nt i) (r i)) := by
  constructor
  · intro h
    obtain ⟨hf, hi, ho, hn, _⟩ := (simulationGuard_parts ci it ot nt g input old new).mp h
    obtain ⟨anchor, ha, _⟩ := (inputCondition_eval it input old new).mp hi
    obtain ⟨p, hp, _⟩ := packSome_exists anchor ot old ha (fun i =>
      (canonicalCondition_eval anchor (ot i) (.old i.succ) (some input) old new ha).mp (ho i))
    obtain ⟨r, hr, _⟩ := packSome_exists anchor nt new (hf.trans ha) (fun i =>
      (canonicalCondition_eval anchor (nt i) (.new i.succ) (some input) old new ha).mp (hn i))
    refine ⟨anchor, p, r, hp, hr, ?_⟩
    rw [hp, hr] at h
    exact (simulationGuard_normalized hs l anchor ci it ot nt g input p r).mp h
  · rintro ⟨anchor, p, r, rfl, rfl, h⟩
    exact (simulationGuard_normalized hs l anchor ci it ot nt g input p r).mpr h

end RegisterAutomata.Compact
