import RegisterAutomata.PSpace.Membership.Parse
import RegisterAutomata.Encoding.RegisterPrecheck
import RegisterAutomata.Compact.CompactWireDecision

/-! Table budgets, compilation of the constants, and the control numberings. -/

namespace RegisterAutomata.PSpace.Mem

open RegisterAutomata
open RegisterAutomata.PSpace
open RegisterAutomata.PSpace.Lang
open RegisterAutomata.PSpace.Lang.Lib
open RegisterAutomata.PSpace.Lang.Examples
open RegisterAutomata.IntegerBinary RegisterAutomata.WireAutomaton RegisterAutomata.CompactWire

variable {C : Type} {μ : C → ℕ} {D : C → Prop} {R : C → ℕ} {env : C → List V}

/-! ### Generic loops over ranges and lists -/

theorem foldr_range_getD {α β : Type} (l : List α) (d : α) (h : α → β → β) (z : β) :
    (List.range l.length).foldr (fun j acc => h (l[j]?.getD d) acc) z =
      l.foldr h z := by
  have e : (List.range l.length).map (fun j => l[j]?.getD d) = l := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [h2]
  conv_rhs => rw [← e]
  rw [List.foldr_map]

theorem foldr_cons_eq_map {α : Type} (f : ℕ → α) (l : List ℕ) :
    l.foldr (fun j acc => f j :: acc) [] = l.map f := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

/-- A list built from the back: element `j` for `j < n`. -/
theorem mtab {α : Type} {enc : α → V} {ne be : E} {n : C → ℕ} {el : C → ℕ → α}
    (hn : MN μ D R env ne n) (hnp : Poly μ D n) {B : C → ℕ} (hB : Poly μ D B)
    (hel : ∀ a j, D a → j < n a → V.size (enc (el a j)) ≤ B a)
    (hb : ∀ acc : C → ℕ → V,
      Poly (Lμ μ) (LD D n) (fun q => frameSize (Lenv env acc q)) →
      MB (Lμ μ) (LD D n) (LR R) (Lenv env acc) be
        (fun q => enc (el q.1 (n q.1 - q.2 - 1)))) :
    MB μ D R env (.fold ne nilE (consE be (v 1)))
      (fun a => .list (((List.range (n a)).map (el a)).map enc)) := by
  have pacc : Poly (Lμ μ) (LD D n) (fun q => V.size (.list
      (((List.range' (n q.1 - q.2) q.2).foldr (fun j acc => el q.1 j :: acc) []).map
        enc))) := by
    refine ((Poly.const 2).add ((lp hnp n).mul
      ((lp hB n).add (Poly.const 1)))).mono fun q hq => ?_
    rw [foldr_cons_eq_map]
    refine le_trans (SB.size_list_le _ (B q.1 + 1) fun x hx => ?_) ?_
    · simp only [List.map_map, List.mem_map, List.mem_range'_1] at hx
      obtain ⟨j, ⟨_, hj⟩, rfl⟩ := hx
      have h1 := hq.2
      exact le_trans (hel q.1 j hq.1 (by omega)) (by omega)
    · simp only [List.length_map, List.length_range']
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hq.2.le) 2
  refine (mfoldr (enc := fun l : List α => .list (l.map enc))
    (h := fun a j acc => el a j :: acc) (z := fun _ => []) hn (mnil hn.frame) pacc
    fun fr => ?_).congr fun a _ => by rw [foldr_cons_eq_map]
  exact mcons (hb _ fr) (la (R := R) fr)

theorem foldr_add_map {α : Type} (f : α → ℕ) (l : List α) :
    l.foldr (fun y acc => f y + acc) 0 = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons y l ih => simp [ih]

/-! ### Table budgets -/

/-- `g` computes the numeric measure `f` of an encoded value. -/
def Measures {α : Type} (enc : α → V) (f : α → ℕ) (g : MF) : Prop :=
  ∀ {C : Type} {μ : C → ℕ} {D : C → Prop} {R : C → ℕ} {env : C → List V} {e : E}
    (x : C → α), MB μ D R env e (fun a => enc (x a)) →
    MN μ D R env (c1 g e) (fun a => f (x a))

theorem sum_le_size {α : Type} (enc : α → V) (f : α → ℕ)
    (h : ∀ x, f x ≤ V.size (enc x)) (l : List α) :
    (l.map f).sum ≤ V.size (.list (l.map enc)) := by
  rw [sizeList]
  induction l with
  | nil => simp
  | cons x l ih =>
      have := h x
      simp only [List.map_cons, List.sum_cons, sizeCons]
      omega

theorem length_le_size {α : Type} (enc : α → V) (l : List α) :
    l.length ≤ V.size (.list (l.map enc)) := by
  rw [sizeList]
  have h := Runtime.valuesSize_ge_length (l.map enc)
  simp only [List.length_map] at h
  omega

theorem measures_len {α : Type} (enc : α → V) :
    Measures (fun l : List α => .list (l.map enc)) List.length .len := by
  intro C μ D R env e x h
  exact mlenMap (enc := enc) h

theorem measures_sum {α : Type} [Inhabited α] {enc : α → V} {f : α → ℕ} {g s : MF}
    (hg : Measures enc f g) (hf : ∀ x, f x ≤ V.size (enc x))
    (hb : body s = sumBody g) (ha : arity s = 1) :
    Measures (fun l : List α => .list (l.map enc)) (fun l => (l.map f).sum) s := by
  intro C μ D R env e x h
  refine call1 s h ha fun pf => ?_
  rw [hb]
  have v0 := vr (R := R) pf 0 (w := fun a => .list ((x a).map enc)) fun _ => rfl
  have pin : Poly μ D (fun a => V.size (.list ((x a).map enc))) := v0.vsize
  have hl := mlenMap (enc := enc) v0
  have pl : Poly μ D (fun a => (x a).length) :=
    pin.mono fun a _ => length_le_size enc _
  refine mlet hl fun pf1 => ?_
  have n0 := vr (R := R) pf1 0 (w := fun a => .nat (x a).length) fun _ => rfl
  have x1 := vr (R := R) pf1 1 (w := fun a => .list ((x a).map enc)) fun _ => rfl
  have key : ∀ a, (List.range (x a).length).foldr
      (fun j acc => f ((x a)[j]?.getD default) + acc) 0 = ((x a).map f).sum := by
    intro a
    rw [foldr_range_getD (x a) default (fun y acc => f y + acc) 0, foldr_add_map]
  have pacc : Poly (Lμ μ) (LD D (fun a => (x a).length))
      (fun q => V.size (.nat ((List.range' ((x q.1).length - q.2) q.2).foldr
        (fun j acc => f ((x q.1)[j]?.getD default) + acc) 0))) := by
    refine ((lp pin _).add (Poly.const 1)).mono fun q hq => ?_
    refine le_trans (nsize_le _) (Nat.add_le_add_right ?_ 1)
    refine le_trans ?_ (sum_le_size enc f hf (x q.1))
    rw [← key q.1]
    have h1 : q.2 < (x q.1).length := hq.2
    have split : List.range (x q.1).length =
        List.range ((x q.1).length - q.2) ++
          List.range' ((x q.1).length - q.2) q.2 := by
      rw [List.range_eq_range', List.range_eq_range']
      have := List.range'_append_1 (s := 0) (m := (x q.1).length - q.2) (n := q.2)
      rw [Nat.zero_add] at this
      rw [this]
      congr 1
      omega
    have mono : ∀ (l : List ℕ) (z : ℕ),
        z ≤ l.foldr (fun j acc => f ((x q.1)[j]?.getD default) + acc) z := by
      intro l z
      induction l with
      | nil => exact le_rfl
      | cons y l ih => exact le_trans ih (Nat.le_add_left _ _)
    rw [split, List.foldr_append]
    exact mono _ _
  refine (mfoldr (enc := fun n : ℕ => V.nat n)
    (h := fun a j acc => f ((x a)[j]?.getD default) + acc) (z := fun _ => 0)
    n0 (mN 0 pf1) pacc fun fr => ?_).congr fun a _ => by rw [key]
  have n2 := lv (R := R) (acc := fun a i => .nat ((List.range' ((x a).length - i) i).foldr
    (fun j acc => f ((x a)[j]?.getD default) + acc) 0))
    (w := fun a => .nat (x a).length) fr 0 fun _ => rfl
  have x3 := lv (R := R) (w := fun a => .list ((x a).map enc)) fr 1 fun _ => rfl
  have idx := mrev fr n2
  have el := mnth (enc := enc) (xs := fun q : C × ℕ => x q.1)
    (w := fun q => (x q.1)[(x q.1).length - q.2 - 1]?.getD default) x3 idx
    (fun q hq => by
      have h1 : q.2 < (x q.1).length := hq.2
      have h2 : (x q.1).length - q.2 - 1 < (x q.1).length := by omega
      simp [h2])
  exact madd (hg _ el) (la (R := R) fr)

theorem rowBudget_le (r : List WireAutomaton.Program) : rowBudget r ≤ V.size (encRow r) :=
  sum_le_size encG List.length (fun g => length_le_size encT g) r

theorem stateBudget_le (r : List (List WireAutomaton.Program)) :
    stateBudget r ≤ V.size (encSRow r) :=
  sum_le_size encRow rowBudget rowBudget_le r

theorem tableBudget_le (t : Table) : tableBudget t ≤ V.size (encTable t) :=
  sum_le_size encSRow stateBudget stateBudget_le t

theorem measures_row : Measures encRow rowBudget .rowB :=
  measures_sum (enc := encG) (measures_len encT) (fun g => length_le_size encT g)
    rfl rfl

theorem measures_state : Measures encSRow stateBudget .stateB :=
  measures_sum (enc := encRow) measures_row rowBudget_le rfl rfl

theorem measures_table : Measures encTable tableBudget .tableB :=
  measures_sum (enc := encSRow) measures_state stateBudget_le rfl rfl

/-! ### Compilation of the constants -/

theorem coreRadius_lt (cs : List SignedConstant) :
    coreRadius cs < 2 ^ V.size (encConsts cs) := by
  induction cs with
  | nil =>
      show 0 < _
      exact Nat.pow_pos (by omega)
  | cons c cs ih =>
      have h1 : c.2 < 2 ^ c.2.size := Nat.lt_size_self _
      have h2 : V.size (encConsts cs) + c.2.size + 1 ≤ V.size (encConsts (c :: cs)) := by
        simp only [encConsts, List.map_cons, sizeList, sizeCons, encC, sizeNil, sizeNat]
        omega
      have h3 : 2 ^ (V.size (encConsts cs) + c.2.size + 1) ≤
          2 ^ V.size (encConsts (c :: cs)) := Nat.pow_le_pow_right (by omega) h2
      rw [pow_succ, pow_add] at h3
      have p1 : 0 < 2 ^ c.2.size := Nat.pow_pos (by omega)
      have p2 : 0 < 2 ^ V.size (encConsts cs) := Nat.pow_pos (by omega)
      have a1 : 2 ^ c.2.size ≤ 2 ^ V.size (encConsts cs) * 2 ^ c.2.size :=
        Nat.le_mul_of_pos_left _ p2
      have a2 : 2 ^ V.size (encConsts cs) ≤ 2 ^ V.size (encConsts cs) * 2 ^ c.2.size :=
        Nat.le_mul_of_pos_right _ p1
      have : coreRadius (c :: cs) = c.2 + coreRadius cs := by simp [coreRadius]
      omega

theorem coreRadius_suffix_le (cs : List SignedConstant) (l : List ℕ) (d : SignedConstant)
    (n k : ℕ) (hk : k ≤ n) (hn : n = cs.length) :
    (List.range' (n - k) k).foldr (fun j acc => (cs[j]?.getD d).2 + acc) 0 ≤
      coreRadius cs := by
  have key : (List.range n).foldr (fun j acc => (cs[j]?.getD d).2 + acc) 0 =
      coreRadius cs := by
    subst hn
    rw [foldr_range_getD cs d (fun y acc => y.2 + acc) 0,
      foldr_add_map (fun y : SignedConstant => y.2)]
    rfl
  have split : List.range n = List.range (n - k) ++ List.range' (n - k) k := by
    rw [List.range_eq_range', List.range_eq_range']
    have := List.range'_append_1 (s := 0) (m := n - k) (n := k)
    rw [Nat.zero_add] at this
    rw [this]
    congr 1
    omega
  have mono : ∀ (l : List ℕ) (z : ℕ),
      z ≤ l.foldr (fun j acc => (cs[j]?.getD d).2 + acc) z := by
    intro l z
    induction l with
    | nil => exact le_rfl
    | cons y l ih => exact le_trans ih (Nat.le_add_left _ _)
  rw [← key, split, List.foldr_append]
  exact mono _ _

theorem pRadius {e : E} {cs : C → List SignedConstant}
    (h : MB μ D R env e (fun a => encConsts (cs a))) :
    MN μ D R env (c1 .radius e) (fun a => coreRadius (cs a)) := by
  refine call1 .radius h rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => .list ((cs a).map encC)) fun _ => rfl
  have pin : Poly μ D (fun a => V.size (.list ((cs a).map encC))) := v0.vsize
  have hl := mlenMap (enc := encC) v0
  have pl : Poly μ D (fun a => (cs a).length) :=
    pin.mono fun a _ => length_le_size encC _
  show MB μ D R _ radiusBody _
  refine mlet hl fun pf1 => ?_
  have n0 := vr (R := R) pf1 0 (w := fun a => .nat (cs a).length) fun _ => rfl
  set d : SignedConstant := (false, 0)
  have key : ∀ a, (List.range (cs a).length).foldr
      (fun j acc => ((cs a)[j]?.getD d).2 + acc) 0 = coreRadius (cs a) := by
    intro a
    rw [foldr_range_getD (cs a) d (fun y acc => y.2 + acc) 0,
      foldr_add_map (fun y : SignedConstant => y.2)]
    rfl
  have pacc : Poly (Lμ μ) (LD D (fun a => (cs a).length))
      (fun q => V.size (.nat ((List.range' ((cs q.1).length - q.2) q.2).foldr
        (fun j acc => ((cs q.1)[j]?.getD d).2 + acc) 0))) := by
    refine ((lp pin _).add (Poly.const 1)).mono fun q hq => ?_
    rw [sizeNat]
    refine Nat.add_le_add_right (Nat.size_le.mpr ?_) 1
    exact lt_of_le_of_lt
      (coreRadius_suffix_le (cs q.1) [] d _ _ hq.2.le rfl) (coreRadius_lt _)
  refine (mfoldr (enc := fun n : ℕ => V.nat n)
    (h := fun a j acc => ((cs a)[j]?.getD d).2 + acc) (z := fun _ => 0)
    n0 (mN 0 pf1) pacc fun fr => ?_).congr fun a _ => by rw [key]
  have n2 := lv (R := R) (acc := fun a i => .nat ((List.range' ((cs a).length - i) i).foldr
    (fun j acc => ((cs a)[j]?.getD d).2 + acc) 0))
    (w := fun a => .nat (cs a).length) fr 0 fun _ => rfl
  have x3 := lv (R := R) (w := fun a => .list ((cs a).map encC)) fr 1 fun _ => rfl
  have el := mnth (enc := encC) (xs := fun q : C × ℕ => cs q.1)
    (w := fun q => (cs q.1)[(cs q.1).length - q.2 - 1]?.getD d) x3 (mrev fr n2)
    (fun q hq => by
      have h1 : q.2 < (cs q.1).length := hq.2
      have h2 : (cs q.1).length - q.2 - 1 < (cs q.1).length := by omega
      simp [h2])
  exact madd (fld1 (x := fun q : C × ℕ => encB ((cs q.1)[(cs q.1).length - q.2 - 1]?.getD d).1)
    (xs := fun _ => []) el) (la (R := R) fr)

theorem pAnchors {e1 e2 : E} {r : C → ℕ} {cs : C → List SignedConstant}
    (h1 : MN μ D R env e1 r) (h2 : MB μ D R env e2 (fun a => encConsts (cs a))) :
    MB μ D R env (c2 .anchors e1 e2)
      (fun a => encNats ((cs a).map fun c => constantAnchor (r a, c))) := by
  refine call2 .anchors h1 h2 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => .nat (r a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .list ((cs a).map encC)) fun _ => rfl
  have pin : Poly μ D (fun a => V.size (.list ((cs a).map encC))) := v1.vsize
  have pr : Poly μ D (fun a => (r a).size) := SN.sizeP v0
  have pl : Poly μ D (fun a => (cs a).length) :=
    pin.mono fun a _ => length_le_size encC _
  show MB μ D R _ anchorsBody _
  refine mlet (mlenMap (enc := encC) v1) fun pf1 => ?_
  have n0 := vr (R := R) pf1 0 (w := fun a => .nat (cs a).length) fun _ => rfl
  set d : SignedConstant := (false, 0)
  have key : ∀ a, (List.range (cs a).length).map
      (fun j => constantAnchor (r a, (cs a)[j]?.getD d)) =
        (cs a).map fun c => constantAnchor (r a, c) := by
    intro a
    have e : (List.range (cs a).length).map (fun j => (cs a)[j]?.getD d) = cs a := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp [h2]
    conv_rhs => rw [← e]
    rw [List.map_map]
    rfl
  have hmag : ∀ (a : C) (j : ℕ), ((cs a)[j]?.getD d).2.size ≤ V.size (.list ((cs a).map encC)) := by
    intro a j
    by_cases hj : j < (cs a).length
    · have hm : encC ((cs a)[j]) ∈ (cs a).map encC :=
        List.mem_map_of_mem (List.getElem_mem hj)
      have := SB.size_mem_le hm
      simp only [encC, size_list2, sizeNat] at this
      simp only [List.getElem?_eq_getElem hj, Option.getD_some]
      omega
    · simp [List.getElem?_eq_none (Nat.le_of_not_lt hj), d]
  have tab := mtab (enc := fun n : ℕ => V.nat n) (n := fun a => (cs a).length)
    (el := fun (a : C) (j : ℕ) => constantAnchor (r a, (cs a)[j]?.getD d)) n0 pl
    (B := fun a => (r a).size + V.size (.list ((cs a).map encC)) + 2)
    ((pr.add pin).add (Poly.const 2))
    (fun a j _ _ => by
      have h1 := hmag a j
      have h2 : (constantAnchor (r a, (cs a)[j]?.getD d)).size ≤
          (r a).size + ((cs a)[j]?.getD d).2.size + 1 := by
        unfold constantAnchor
        cases ((cs a)[j]?.getD d).1
        · rw [cond_false, Nat.size_le, pow_succ, pow_add]
          have hx := Nat.lt_size_self (r a)
          have hy := Nat.lt_size_self ((cs a)[j]?.getD d).2
          have px : 0 < 2 ^ (r a).size := Nat.pow_pos (by omega)
          have py : 0 < 2 ^ ((cs a)[j]?.getD d).2.size := Nat.pow_pos (by omega)
          have a1 : 2 ^ (r a).size ≤
              2 ^ (r a).size * 2 ^ ((cs a)[j]?.getD d).2.size :=
            Nat.le_mul_of_pos_right _ py
          have a2 : 2 ^ ((cs a)[j]?.getD d).2.size ≤
              2 ^ (r a).size * 2 ^ ((cs a)[j]?.getD d).2.size :=
            Nat.le_mul_of_pos_left _ px
          dsimp only
          omega
        · rw [cond_true]
          exact le_trans (Nat.size_le_size (Nat.sub_le _ _)) (by dsimp only; omega)
      rw [sizeNat]
      omega)
    (be := letE (nthX (v 4) (revX (v 2)))
      (iteE (f0 (v 0)) (subX (v 4) (f1 (v 0))) (addX (v 4) (f1 (v 0)))))
    (fun acc fr => by
      have n2 := lv (R := R) (acc := acc) (w := fun a => .nat (cs a).length) fr 0 fun _ => rfl
      have r3 := lv (R := R) (acc := acc) (w := fun a => .nat (r a)) fr 1 fun _ => rfl
      have x4 := lv (R := R) (acc := acc) (w := fun a => .list ((cs a).map encC)) fr 2
        fun _ => rfl
      have el := mnth (enc := encC) (xs := fun q : C × ℕ => cs q.1)
        (w := fun q => (cs q.1)[(cs q.1).length - q.2 - 1]?.getD d) x4 (mrev fr n2)
        (fun q hq => by
          have h1 : q.2 < (cs q.1).length := hq.2
          have h2 : (cs q.1).length - q.2 - 1 < (cs q.1).length := by omega
          simp [h2])
      refine mlet el fun pf2 => ?_
      set c : C × ℕ → SignedConstant :=
        fun q => (cs q.1)[(cs q.1).length - q.2 - 1]?.getD d with hc
      have c0 := vr (R := LR R) pf2 0 (w := fun q => .list [encB (c q).1, .nat (c q).2])
        fun _ => rfl
      have r4 := vr (R := LR R) pf2 4 (w := fun q => .nat (r q.1)) fun _ => rfl
      have mag := fld1 (x := fun q => encB (c q).1) (xs := fun _ => []) c0
      have neg := (fld0 (x := fun q => encB (c q).1) (xs := fun q => [.nat (c q).2])
        c0).congr (val' := fun q => .nat (if (c q).1 = true then 1 else 0))
        fun q _ => by cases h : (c q).1 <;> simp [encB, bnat]
      refine (mite neg (res (msub r4 mag) fun _ h => h.1)
        (res (madd r4 mag) fun _ h => h.1)).congr fun q _ => ?_
      show _ = V.nat (constantAnchor (r q.1, c q))
      unfold constantAnchor
      cases h : (c q).1 <;> simp [h])
  refine tab.congr fun a _ => ?_
  rw [key]
  rfl

/-! ### Compiled arguments -/

def encSpec (s : WireSpec) : V := .list [.nat s.1, .nat s.2.1, encNats s.2.2]
def encW (w : CompileArgs) : V := .list [encSpec w.1, .nat w.2.1, encM w.2.2]

section Access

variable {e : E} {w : C → CompileArgs}
  (h : MB μ D R env e (fun a => encW (w a)))
include h

theorem aSpec : MB μ D R env (f0 e) (fun a => encSpec (w a).1) :=
  fld0 (x := fun a => encSpec (w a).1)
    (xs := fun a => [.nat (w a).2.1, encM (w a).2.2]) h

theorem aAlpha : MN μ D R env (alphaA e) (fun a => (w a).2.1) :=
  fld1 (x := fun a => encSpec (w a).1) (y := fun a => .nat (w a).2.1)
    (xs := fun a => [encM (w a).2.2]) h

theorem aMach : MB μ D R env (machE e) (fun a => encM (w a).2.2) :=
  fld2 (x := fun a => encSpec (w a).1) (y := fun a => .nat (w a).2.1)
    (z := fun a => encM (w a).2.2) (xs := fun _ => []) h

theorem aS : MN μ D R env (specS e) (fun a => (w a).1.1) :=
  fld0 (x := fun a => .nat (w a).1.1)
    (xs := fun a => [.nat (w a).1.2.1, encNats (w a).1.2.2]) (aSpec h)

theorem aZ : MN μ D R env (specZ e) (fun a => (w a).1.2.1) :=
  fld1 (x := fun a => .nat (w a).1.1) (y := fun a => .nat (w a).1.2.1)
    (xs := fun a => [encNats (w a).1.2.2]) (aSpec h)

theorem aAnchors : MB μ D R env (specA e) (fun a => encNats (w a).1.2.2) :=
  fld2 (x := fun a => .nat (w a).1.1) (y := fun a => .nat (w a).1.2.1)
    (z := fun a => encNats (w a).1.2.2) (xs := fun _ => []) (aSpec h)

theorem aTriple : MB μ D R env (f0 (machE e)) (fun a => encT (w a).2.2.1) :=
  fld0 (x := fun a => encT (w a).2.2.1)
    (xs := fun a => [encBools (w a).2.2.2.1, encTable (w a).2.2.2.2]) (aMach h)

theorem aQ : MN μ D R env (machQ e) (fun a => (w a).2.2.1.1) :=
  fld0 (x := fun a => .nat (w a).2.2.1.1)
    (xs := fun a => [.nat (w a).2.2.1.2.1, .nat (w a).2.2.1.2.2]) (aTriple h)

theorem aK : MN μ D R env (machK e) (fun a => (w a).2.2.1.2.1) :=
  fld1 (x := fun a => .nat (w a).2.2.1.1) (y := fun a => .nat (w a).2.2.1.2.1)
    (xs := fun a => [.nat (w a).2.2.1.2.2]) (aTriple h)

theorem aI : MN μ D R env (machI e) (fun a => (w a).2.2.1.2.2) :=
  fld2 (x := fun a => .nat (w a).2.2.1.1) (y := fun a => .nat (w a).2.2.1.2.1)
    (z := fun a => .nat (w a).2.2.1.2.2) (xs := fun _ => []) (aTriple h)

theorem aFinals : MB μ D R env (machF e) (fun a => encBools (w a).2.2.2.1) :=
  fld1 (x := fun a => encT (w a).2.2.1) (y := fun a => encBools (w a).2.2.2.1)
    (xs := fun a => [encTable (w a).2.2.2.2]) (aMach h)

theorem aTable : MB μ D R env (machT e) (fun a => encTable (w a).2.2.2.2) :=
  fld2 (x := fun a => encT (w a).2.2.1) (y := fun a => encBools (w a).2.2.2.1)
    (z := fun a => encTable (w a).2.2.2.2) (xs := fun _ => []) (aMach h)

theorem aRegs : MN μ D R env (regCountX e) (fun a => registerCount (w a)) :=
  msucc (aK h)

end Access

/-! ### Control numberings -/

theorem pStateControl {e1 e2 e3 : E} {k s p : C → ℕ}
    (h1 : MN μ D R env e1 k) (h2 : MN μ D R env e2 s) (h3 : MN μ D R env e3 p)
    (hk : Poly μ D k) :
    MN μ D R env (c3 .stateControl e1 e2 e3)
      (fun a => CompactWire.stateControl (k a, s a, p a)) := by
  refine call3 .stateControl h1 h2 h3 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => .nat (k a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (s a)) fun _ => rfl
  have v2 := vr (R := R) pf 2 (w := fun a => .nat (p a)) fun _ => rfl
  exact mdiv (mpred v2) (mpow (madd v1 (mN 2 pf)) v0 hk)
    fun a _ => Nat.pow_pos (by omega)

theorem pStateDigit {e1 e2 e3 e4 : E} {k s p i : C → ℕ}
    (h1 : MN μ D R env e1 k) (h2 : MN μ D R env e2 s) (h3 : MN μ D R env e3 p)
    (h4 : MN μ D R env e4 i) (hk : Poly μ D k) (hi : Poly μ D i) :
    MN μ D R env (c4 .stateDigit e1 e2 e3 e4)
      (fun a => CompactWire.stateDigit (k a, s a, p a) (i a)) := by
  refine call4 .stateDigit h1 h2 h3 h4 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => .nat (k a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (s a)) fun _ => rfl
  have v2 := vr (R := R) pf 2 (w := fun a => .nat (p a)) fun _ => rfl
  have v3 := vr (R := R) pf 3 (w := fun a => .nat (i a)) fun _ => rfl
  have s2 := madd v1 (mN 2 pf)
  exact mmod (mdiv (mmod (mpred v2) (mpow s2 v0 hk) fun a _ => Nat.pow_pos (by omega))
    (mpow s2 v3 hi) fun a _ => Nat.pow_pos (by omega)) s2 fun a _ => by omega

/-- Digits are smaller than the base, which gives a uniform size bound. -/
theorem stateDigit_size (k s p i : ℕ) :
    (CompactWire.stateDigit (k, s, p) i).size ≤ (s + 2).size :=
  Nat.size_le_size (Nat.mod_lt _ (by omega)).le

theorem pStateTags {e1 e2 e3 : E} {k s p : C → ℕ}
    (h1 : MN μ D R env e1 k) (h2 : MN μ D R env e2 s) (h3 : MN μ D R env e3 p)
    (hk : Poly μ D k) :
    MB μ D R env (c3 .stateTags e1 e2 e3)
      (fun a => encNats (stateTags (k a, s a, p a))) := by
  refine call3 .stateTags h1 h2 h3 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => .nat (k a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (s a)) fun _ => rfl
  have ps2 : Poly μ D (fun a => (s a + 2).size) :=
    SN.sizeP (madd v1 (mN 2 pf))
  exact mtab (enc := fun n : ℕ => V.nat n) (n := k)
    (el := fun a j => CompactWire.stateDigit (k a, s a, p a) j) v0 hk
    (B := fun a => (s a + 2).size + 1) (ps2.add (Poly.const 1))
    (fun a j _ _ => by
      rw [sizeNat]
      exact Nat.add_le_add_right (stateDigit_size _ _ _ _) 1)
    (be := c4 .stateDigit (v 2) (v 3) (v 4) (revX (v 2)))
    (fun acc fr => by
      have k2 := lv (R := R) (acc := acc) (w := fun a => .nat (k a)) fr 0 fun _ => rfl
      have s3 := lv (R := R) (acc := acc) (w := fun a => .nat (s a)) fr 1 fun _ => rfl
      have p4 := lv (R := R) (acc := acc) (w := fun a => .nat (p a)) fr 2 fun _ => rfl
      exact pStateDigit k2 s3 p4 (mrev fr k2) (lp hk _)
        ((lp hk _).mono fun q _ => by omega))

theorem stateTags_eq_zeroTags (k s p z : ℕ) :
    stateTags (k, s, p) = zeroTags k z ↔
      ∀ i < k, CompactWire.stateDigit (k, s, p) i = z + 1 := by
  unfold stateTags zeroTags
  rw [List.map_inj_left]
  simp [List.mem_range]

theorem pTagsZero {e1 e2 e3 e4 : E} {k s p z : C → ℕ}
    (h1 : MN μ D R env e1 k) (h2 : MN μ D R env e2 s) (h3 : MN μ D R env e3 p)
    (h4 : MN μ D R env e4 z) (hk : Poly μ D k) :
    MP μ D R env (c4 .tagsZero e1 e2 e3 e4)
      (fun a => stateTags (k a, s a, p a) = zeroTags (k a) (z a)) := by
  refine call4 .tagsZero h1 h2 h3 h4 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => .nat (k a)) fun _ => rfl
  set ok : C → ℕ → ℕ := fun a n =>
    if ∀ i < n, CompactWire.stateDigit (k a, s a, p a) i = z a + 1 then 1 else 0
    with hok
  have pacc : Poly (Lμ μ) (LD D k) (fun q => V.size (.nat (ok q.1 q.2))) :=
    (Poly.const 2).mono fun q _ => by
      simp only [hok]
      split
      · rw [sizeOne]
      · rw [sizeZero]; omega
  have main : MB μ D R (fun a => [.nat (k a), .nat (s a), .nat (p a), .nat (z a)])
      tagsZeroBody (fun a => .nat (ok a (k a))) := by
    refine mfold k (fun a i => .nat (ok a i)) v0
      ((mN 1 pf).congr fun a _ => by simp [hok]) pacc fun fr => ?_
    have c0 := lc (R := R) fr
    have k2 := lv (R := R) (acc := fun a i => .nat (ok a i)) (w := fun a => .nat (k a)) fr 0
      fun _ => rfl
    have s3 := lv (R := R) (acc := fun a i => .nat (ok a i)) (w := fun a => .nat (s a)) fr 1
      fun _ => rfl
    have p4 := lv (R := R) (acc := fun a i => .nat (ok a i)) (w := fun a => .nat (p a)) fr 2
      fun _ => rfl
    have z5 := lv (R := R) (acc := fun a i => .nat (ok a i)) (w := fun a => .nat (z a)) fr 3
      fun _ => rfl
    have dg := pStateDigit k2 s3 p4 c0 (lp hk _)
      ((lp hk _).mono fun q hq => hq.2.le)
    refine (mite (meq dg (msucc z5)) (res (la (R := R) fr) fun _ h => h.1)
      (mN 0 (fr.restrict fun _ h => h.1))).congr fun q _ => ?_
    simp only [hok, Nat.forall_lt_succ_right]
    by_cases h : CompactWire.stateDigit (k q.1, s q.1, p q.1) q.2 = z q.1 + 1
    · simp [h]
    · simp [h]
  refine main.congr fun a _ => ?_
  simp only [hok, stateTags_eq_zeroTags]

theorem pAlphabetSize {e : E} {w : C → CompileArgs}
    (h : MB μ D R env e (fun a => encW (w a))) :
    MN μ D R env (c1 .alphabetSize e) (fun a => alphabetSize (w a)) := by
  refine call1 .alphabetSize h rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encW (w a)) fun _ => rfl
  exact madd (mmul (aAlpha v0) (madd (aS v0) (mN 2 pf))) (mN 1 pf)

theorem pControlSize {e : E} {w : C → CompileArgs}
    (h : MB μ D R env e (fun a => encW (w a)))
    (hk : Poly μ D (fun a => (w a).2.2.1.2.1)) :
    MN μ D R env (c1 .controlSize e) (fun a => controlSize (w a)) := by
  refine call1 .controlSize h rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encW (w a)) fun _ => rfl
  exact madd (mmul (aQ v0) (mpow (madd (aS v0) (mN 2 pf)) (aK v0) hk)) (mN 1 pf)

theorem pDenseControl {e1 e2 e3 : E} {k L n : C → ℕ}
    (h1 : MN μ D R env e1 k) (h2 : MN μ D R env e2 L) (h3 : MN μ D R env e3 n)
    (hk : Poly μ D k) :
    MN μ D R env (c3 .denseControl e1 e2 e3)
      (fun a => denseControl (k a, L a, n a)) := by
  refine call3 .denseControl h1 h2 h3 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => .nat (k a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (L a)) fun _ => rfl
  have v2 := vr (R := R) pf 2 (w := fun a => .nat (n a)) fun _ => rfl
  exact mdiv v2 (mpow (msucc v1) v0 hk) fun a _ => Nat.pow_pos (by omega)

theorem pDenseDigit {e1 e2 e3 e4 : E} {k L n i : C → ℕ}
    (h1 : MN μ D R env e1 k) (h2 : MN μ D R env e2 L) (h3 : MN μ D R env e3 n)
    (h4 : MN μ D R env e4 i) (hk : Poly μ D k) (hi : Poly μ D i) :
    MN μ D R env (c4 .denseDigit e1 e2 e3 e4)
      (fun a => denseDigit (k a, L a, n a) (i a)) := by
  refine call4 .denseDigit h1 h2 h3 h4 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => .nat (k a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (L a)) fun _ => rfl
  have v2 := vr (R := R) pf 2 (w := fun a => .nat (n a)) fun _ => rfl
  have v3 := vr (R := R) pf 3 (w := fun a => .nat (i a)) fun _ => rfl
  have s := msucc v1
  exact mmod (mdiv (mmod v2 (mpow s v0 hk) fun a _ => Nat.pow_pos (by omega))
    (mpow s v3 hi) fun a _ => Nat.pow_pos (by omega)) s fun a _ => by omega

theorem pDenseValues {e1 e2 e3 : E} {k L n : C → ℕ}
    (h1 : MN μ D R env e1 k) (h2 : MN μ D R env e2 L) (h3 : MN μ D R env e3 n)
    (hk : Poly μ D k) :
    MB μ D R env (c3 .denseValues e1 e2 e3)
      (fun a => encNats (denseValues (k a, L a, n a))) := by
  refine call3 .denseValues h1 h2 h3 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => .nat (k a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (L a)) fun _ => rfl
  have ps : Poly μ D (fun a => (L a + 1).size) := SN.sizeP (msucc v1)
  exact mtab (enc := fun n : ℕ => V.nat n) (n := k)
    (el := fun a j => denseDigit (k a, L a, n a) j) v0 hk
    (B := fun a => (L a + 1).size + 1) (ps.add (Poly.const 1))
    (fun a j _ _ => by
      rw [sizeNat]
      exact Nat.add_le_add_right
        (Nat.size_le_size (Nat.mod_lt _ (Nat.succ_pos _)).le) 1)
    (be := c4 .denseDigit (v 2) (v 3) (v 4) (revX (v 2)))
    (fun acc fr => by
      have k2 := lv (R := R) (acc := acc) (w := fun a => .nat (k a)) fr 0 fun _ => rfl
      have L3 := lv (R := R) (acc := acc) (w := fun a => .nat (L a)) fr 1 fun _ => rfl
      have n4 := lv (R := R) (acc := acc) (w := fun a => .nat (n a)) fr 2 fun _ => rfl
      exact pDenseDigit k2 L3 n4 (mrev fr k2) (lp hk _)
        ((lp hk _).mono fun q _ => by omega))

end RegisterAutomata.PSpace.Mem
