import RegisterAutomata.PSpace.Lang.SpaceClass

/-!
Arithmetic and list combinators for polynomial-space AL programs.
Numbers may be exponentially large in value; only their size is bounded.
-/

namespace RegisterAutomata.PSpace.Lang

open RegisterAutomata.PSpace
open RegisterAutomata.PSpace.Lang.Examples
open RegisterAutomata.PSpace.Lang.Lib
open RegisterAutomata.PSpace.Lang.Runtime

variable {C : Type} {F : Type} [Fintype F] [DecidableEq F] {P : Program F}
  {μ : C → ℕ} {D : C → Prop} {R : C → ℕ} {env : C → List V}

/-- `e` computes the number `n`; only the size of `n` is polynomial. -/
abbrev SN (P : Program F) (μ : C → ℕ) (D : C → Prop) (R : C → ℕ)
    (env : C → List V) (e : Expr F) (n : C → ℕ) : Prop :=
  SB P μ D R env e (fun a => .nat (n a))

abbrev bnat (b : Bool) : ℕ := if b then 1 else 0

namespace SN

theorem sizeP {e : Expr F} {n : C → ℕ} (h : SN P μ D R env e n) :
    Poly μ D (fun a => (n a).size) :=
  h.vsize.mono fun a _ => by rw [sizeNat]; omega

theorem mk' {n : C → ℕ} (h : Poly μ D (fun a => (n a).size)) :
    Poly μ D (fun a => V.size (.nat (n a))) :=
  (h.add (Poly.const 1)).mono fun a _ => by rw [sizeNat]

theorem congr {e : Expr F} {n n' : C → ℕ} (h : SN P μ D R env e n)
    (hn : ∀ a, D a → n a = n' a) : SN P μ D R env e n' :=
  SB.congr h fun a ha => by rw [hn a ha]

theorem lit (k : ℕ) (henv : Poly μ D (fun a => frameSize (env a))) :
    SN P μ D R env (.lit (.nat k)) (fun _ => k) :=
  SB.lit _ henv

theorem var {i : ℕ} {n : C → ℕ} (henv : Poly μ D (fun a => frameSize (env a)))
    (h : ∀ a, D a → (env a)[i]? = some (.nat (n a))) :
    SN P μ D R env (.var i) n :=
  SB.var henv h

theorem pairFrame {x y : C → ℕ} (hx : Poly μ D (fun a => (x a).size))
    (hy : Poly μ D (fun a => (y a).size)) :
    Poly μ D (fun a => frameSize [V.nat (x a), V.nat (y a)]) :=
  ((hx.add hy).add (Poly.const 4)).mono fun a _ => by
    simp only [frameSize, List.length_cons, List.length_nil, sizeCons, sizeNil,
      sizeNat]
    omega

theorem args2 {e1 e2 : Expr F} {x y : C → ℕ} (h1 : SN P μ D R env e1 x)
    (h2 : SN P μ D R env e2 y) :
    SBL P μ D R env [e1, e2] (fun a => [.nat (x a), .nat (y a)]) :=
  SB.cons_list h1 (SB.cons_list h2 (SB.nil_list h1.frame))

theorem add (f : F) (hb : P.body f = addE 0 1) (ha : P.arity f = 2)
    {e1 e2 : Expr F} {x y : C → ℕ} (h1 : SN P μ D R env e1 x)
    (h2 : SN P μ D R env e2 y) :
    SN P μ D R env (.call f [e1, e2]) (fun a => x a + y a) := by
  have ps : Poly μ D (fun a => (x a + y a).size) :=
    ((h1.sizeP.add h2.sizeP).add (Poly.const 1)).mono fun a _ => by
      rw [Nat.size_le, pow_succ, pow_add]
      have hx := Nat.lt_size_self (x a)
      have hy := Nat.lt_size_self (y a)
      have px : 0 < 2 ^ (x a).size := Nat.pow_pos (by omega)
      have py : 0 < 2 ^ (y a).size := Nat.pow_pos (by omega)
      have a1 : 2 ^ (x a).size ≤ 2 ^ (x a).size * 2 ^ (y a).size :=
        Nat.le_mul_of_pos_right _ py
      have a2 : 2 ^ (y a).size ≤ 2 ^ (x a).size * 2 ^ (y a).size :=
        Nat.le_mul_of_pos_left _ px
      omega
  have pf := pairFrame h1.sizeP h2.sizeP
  refine SB.call (args2 h1 h2) (fun _ _ => by simp [ha]) ?_
  rw [hb]
  exact ⟨pf, mk' ps, fun a => addSpace (frameSize [V.nat (x a), V.nat (y a)]) (x a) (y a),
    (((Poly.const 2).mul pf).add ((Poly.const 8).mul ps)).add (Poly.const 20),
    fun a _ => ⟨_, (add_evalB rfl rfl).mono le_rfl (Nat.le_add_right _ _)⟩⟩

theorem sub (f : F) (hb : P.body f = subE 0 1) (ha : P.arity f = 2)
    {e1 e2 : Expr F} {x y : C → ℕ} (h1 : SN P μ D R env e1 x)
    (h2 : SN P μ D R env e2 y) :
    SN P μ D R env (.call f [e1, e2]) (fun a => x a - y a) := by
  have ps : Poly μ D (fun a => (x a - y a).size) :=
    h1.sizeP.mono fun a _ => Nat.size_le_size (Nat.sub_le _ _)
  have pm : Poly μ D (fun a => (x a).size + (y a).size) := h1.sizeP.add h2.sizeP
  have pf := pairFrame h1.sizeP h2.sizeP
  refine SB.call (args2 h1 h2) (fun _ _ => by simp [ha]) ?_
  rw [hb]
  exact ⟨pf, mk' ps, fun a => subSpace (frameSize [V.nat (x a), V.nat (y a)])
      ((x a).size + (y a).size),
    (((Poly.const 2).mul pf).add ((Poly.const 8).mul pm)).add (Poly.const 20),
    fun a _ => ⟨_, (sub_evalB rfl rfl (by omega) (by omega)).mono le_rfl
      (Nat.le_add_right _ _)⟩⟩

theorem size_mul_le (x y : ℕ) : (x * y).size ≤ x.size + y.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self x) (Nat.lt_size_self y)

theorem mul (f : F) (hb : P.body f = mulE 0 1) (ha : P.arity f = 2)
    {e1 e2 : Expr F} {x y : C → ℕ} (h1 : SN P μ D R env e1 x)
    (h2 : SN P μ D R env e2 y) :
    SN P μ D R env (.call f [e1, e2]) (fun a => x a * y a) := by
  have pm : Poly μ D (fun a => (x a).size + (y a).size) := h1.sizeP.add h2.sizeP
  have ps : Poly μ D (fun a => (x a * y a).size) :=
    pm.mono fun a _ => size_mul_le _ _
  have pt : Poly μ D (fun a => (x a).size + (y a).size + (x a * y a).size) :=
    pm.add ps
  have pf := pairFrame h1.sizeP h2.sizeP
  refine SB.call (args2 h1 h2) (fun _ _ => by simp [ha]) ?_
  rw [hb]
  exact ⟨pf, mk' ps, fun a => mulSpace (frameSize [V.nat (x a), V.nat (y a)])
      ((x a).size + (y a).size + (x a * y a).size),
    (((Poly.const 3).mul pf).add ((Poly.const 16).mul pt)).add (Poly.const 40),
    fun a _ => ⟨_, (mul_evalB rfl rfl (by omega) (by omega) (by omega)).mono le_rfl
      (Nat.le_add_right _ _)⟩⟩

theorem divmod (f : F) (hb : P.body f = divModE 0 1) (ha : P.arity f = 2)
    {e1 e2 : Expr F} {x y : C → ℕ} (h1 : SN P μ D R env e1 x)
    (h2 : SN P μ D R env e2 y) (hpos : ∀ a, D a → 0 < y a) :
    SB P μ D R env (.call f [e1, e2]) (fun a => qrV (x a) (y a)) := by
  have pm : Poly μ D (fun a => (x a).size + (y a).size) := h1.sizeP.add h2.sizeP
  have pq : Poly μ D (fun a => V.size (qrV (x a) (y a))) :=
    (((Poly.const 2).mul h1.sizeP).add (Poly.const 6)).mono fun a _ =>
      qrV_size (x a) (y a) (x a).size le_rfl
  have pf := pairFrame h1.sizeP h2.sizeP
  refine SB.call (args2 h1 h2) (fun _ _ => by simp [ha]) ?_
  rw [hb]
  exact ⟨pf, pq, fun a => divSpace (frameSize [V.nat (x a), V.nat (y a)])
      ((x a).size + (y a).size),
    (((Poly.const 6).mul pf).add ((Poly.const 60).mul pm)).add (Poly.const 300),
    fun a had => ⟨_, (divMod_evalB rfl rfl (hpos a had) (by omega) (by omega)).mono
      le_rfl (Nat.le_add_right _ _)⟩⟩

def divX (f : F) (x y : Expr F) : Expr F := .op .head [.call f [x, y]]
def modX (f : F) (x y : Expr F) : Expr F := .op .head [.op .tail [.call f [x, y]]]

theorem div (f : F) (hb : P.body f = divModE 0 1) (ha : P.arity f = 2)
    {e1 e2 : Expr F} {x y : C → ℕ} (h1 : SN P μ D R env e1 x)
    (h2 : SN P μ D R env e2 y) (hpos : ∀ a, D a → 0 < y a) :
    SN P μ D R env (divX f e1 e2) (fun a => x a / y a) :=
  SB.op1 (divmod f hb ha h1 h2 hpos) (by simp [AllowedOp])
    (fun _ _ => by simp [qrV, evalOp])

theorem mod (f : F) (hb : P.body f = divModE 0 1) (ha : P.arity f = 2)
    {e1 e2 : Expr F} {x y : C → ℕ} (h1 : SN P μ D R env e1 x)
    (h2 : SN P μ D R env e2 y) (hpos : ∀ a, D a → 0 < y a) :
    SN P μ D R env (modX f e1 e2) (fun a => x a % y a) := by
  have ht : SB P μ D R env (.op .tail [.call f [e1, e2]])
      (fun a => .list [.nat (x a % y a)]) :=
    SB.op1 (divmod f hb ha h1 h2 hpos) (by simp [AllowedOp])
      (fun _ _ => by simp [qrV, evalOp])
  exact SB.op1 ht (by simp [AllowedOp]) (fun _ _ => by simp [evalOp])

theorem succ {e : Expr F} {x : C → ℕ} (h : SN P μ D R env e x) :
    SN P μ D R env (.op .succ [e]) (fun a => x a + 1) :=
  SB.op1 h (by simp [AllowedOp]) (fun _ _ => by simp [evalOp])

theorem pred {e : Expr F} {x : C → ℕ} (h : SN P μ D R env e x) :
    SN P μ D R env (.op .pred [e]) (fun a => x a - 1) :=
  SB.op1 h (by simp [AllowedOp]) (fun _ _ => by simp [evalOp])

theorem isZero {e : Expr F} {x : C → ℕ} (h : SN P μ D R env e x) :
    SN P μ D R env (.op .isZero [e]) (fun a => if x a = 0 then 1 else 0) :=
  SB.op1 h (by simp [AllowedOp]) (fun _ _ => by simp [evalOp])

end SN

namespace SB

/-- A branch on a number being zero. -/
theorem ifZero {c y n : Expr F} {x : C → ℕ} {v1 v2 : C → V}
    (hc : SN P μ D R env c x)
    (hy : SB P μ (fun a => D a ∧ x a = 0) R env y v1)
    (hn : SB P μ (fun a => D a ∧ ¬x a = 0) R env n v2) :
    SB P μ D R env (.ite (.op .isZero [c]) y n)
      (fun a => if x a = 0 then v1 a else v2 a) :=
  SB.ite (fun a => x a = 0) (SN.isZero hc) hy hn

theorem head {e : Expr F} {v : C → V} {vs : C → List V}
    (h : SB P μ D R env e (fun a => .list (v a :: vs a))) :
    SB P μ D R env (.op .head [e]) v :=
  SB.op1 h (by simp [AllowedOp]) (fun _ _ => by simp [evalOp])

theorem tail {e : Expr F} {vs : C → List V}
    (h : SB P μ D R env e (fun a => .list (vs a))) :
    SB P μ D R env (.op .tail [e]) (fun a => .list (vs a).tail) :=
  SB.op1 h (by simp [AllowedOp]) (fun _ _ => by simp [evalOp])

theorem isNil {e : Expr F} {vs : C → List V}
    (h : SB P μ D R env e (fun a => .list (vs a))) :
    SN P μ D R env (.op .isNil [e]) (fun a => if (vs a).isEmpty then 1 else 0) :=
  SB.op1 h (by simp [AllowedOp]) (fun _ _ => by simp [evalOp])

/-- The `i`-th element of a list expression. -/
def fldE : ℕ → Expr F → Expr F
  | 0, e => .op .head [e]
  | i + 1, e => fldE i (.op .tail [e])

theorem fld {e : Expr F} {vs : C → List V} {v : C → V} (i : ℕ)
    (h : SB P μ D R env e (fun a => .list (vs a)))
    (hv : ∀ a, D a → (vs a)[i]? = some (v a)) :
    SB P μ D R env (fldE i e) v := by
  induction i generalizing e vs with
  | zero =>
      have h' : SB P μ D R env e (fun a => .list (v a :: (vs a).tail)) :=
        h.congr fun a ha => by
          have := hv a ha
          cases hl : vs a with
          | nil => simp [hl] at this
          | cons x l =>
              simp only [hl, List.getElem?_cons_zero, Option.some.injEq] at this
              simp [this]
      exact SB.head h'
  | succ i ih =>
      refine ih (SB.tail h) fun a ha => ?_
      rw [List.getElem?_tail]
      exact hv a ha

/-- A prefix or suffix of a list value is no larger. -/
theorem size_drop_le (n : ℕ) (l : List V) :
    V.size (.list (l.drop n)) ≤ V.size (.list l) := by
  rw [sizeList, sizeList]
  have h := Runtime.valuesSize_append (l.take n) (l.drop n)
  rw [List.take_append_drop] at h
  omega

theorem size_take_le (n : ℕ) (l : List V) :
    V.size (.list (l.take n)) ≤ V.size (.list l) := by
  rw [sizeList, sizeList]
  have h := Runtime.valuesSize_append (l.take n) (l.drop n)
  rw [List.take_append_drop] at h
  omega

theorem size_mem_le {v : V} {l : List V} (h : v ∈ l) : V.size v ≤ V.size (.list l) := by
  rw [sizeList]
  have : V.size v ≤ valuesSize l := by
    unfold valuesSize
    exact List.le_sum_of_mem (List.mem_map_of_mem h)
  omega

/-- The loop context obtained by entering a `fold`. -/
theorem loopFrame {N : C → ℕ} {acc : C → ℕ → V}
    (henv : Poly μ D (fun a => frameSize (env a)))
    (hN : Poly μ D (fun a => (N a).size))
    (hacc : Poly (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < N q.1)
      (fun q => V.size (acc q.1 q.2))) :
    Poly (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < N q.1)
      (fun q => frameSize (.nat q.2 :: acc q.1 q.2 :: env q.1)) := by
  have h1 := henv.comap (fun q : C × ℕ => q.1)
    (D' := fun q => D q.1 ∧ q.2 < N q.1) fun _ h => h.1
  have h2 := hN.comap (fun q : C × ℕ => q.1)
    (D' := fun q => D q.1 ∧ q.2 < N q.1) fun _ h => h.1
  refine (((h1.add h2).add hacc).add (Poly.const 3)).mono fun q hq => ?_
  rw [frameSize_cons2, sizeNat]
  have : q.2.size ≤ (N q.1).size := Nat.size_le_size hq.2.le
  omega

theorem loopIndex {N : C → ℕ} {acc : C → ℕ → V}
    (henv : Poly (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < N q.1)
      (fun q => frameSize (.nat q.2 :: acc q.1 q.2 :: env q.1))) :
    SN P (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < N q.1) (fun q => R q.1)
      (fun q => .nat q.2 :: acc q.1 q.2 :: env q.1) (.var 0) (fun q => q.2) :=
  SB.var henv fun _ _ => rfl

theorem loopAcc {N : C → ℕ} {acc : C → ℕ → V}
    (henv : Poly (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < N q.1)
      (fun q => frameSize (.nat q.2 :: acc q.1 q.2 :: env q.1))) :
    SB P (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < N q.1) (fun q => R q.1)
      (fun q => .nat q.2 :: acc q.1 q.2 :: env q.1) (.var 1)
      (fun q => acc q.1 q.2) :=
  SB.var henv fun _ _ => rfl

/-- Move an outer variable into a loop body. -/
theorem lift {e : Expr F} {i : ℕ} {v : C → V} {N : C → ℕ} {acc : C → ℕ → V}
    (henv : Poly (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < N q.1)
      (fun q => frameSize (.nat q.2 :: acc q.1 q.2 :: env q.1)))
    (h : ∀ a, D a → (env a)[i]? = some (v a)) :
    SB P (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < N q.1) (fun q => R q.1)
      (fun q => .nat q.2 :: acc q.1 q.2 :: env q.1) (.var (i + 2))
      (fun q => v q.1) :=
  SB.var henv fun q hq => by simpa using h q.1 hq.1

/-- Drop `k` elements. -/
def dropE (ke xe : Expr F) : Expr F := .fold ke xe (.op .tail [.var 1])

theorem drop {ke xe : Expr F} {k : C → ℕ} {vs : C → List V}
    (hk : SN P μ D R env ke k)
    (hx : SB P μ D R env xe (fun a => .list (vs a))) :
    SB P μ D R env (dropE ke xe) (fun a => .list ((vs a).drop (k a))) := by
  have pacc : Poly (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < k q.1)
      (fun q => V.size (.list ((vs q.1).drop q.2))) :=
    (hx.vsize.comap (fun q : C × ℕ => q.1) fun _ h => h.1).mono fun q _ =>
      size_drop_le _ _
  have fr := loopFrame (acc := fun a i => .list ((vs a).drop i)) hx.frame hk.sizeP pacc
  have hstep : SB P (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < k q.1)
      (fun q => R q.1) (fun q => .nat q.2 :: .list ((vs q.1).drop q.2) :: env q.1)
      (.op .tail [.var 1]) (fun q => .list ((vs q.1).drop (q.2 + 1))) :=
    (SB.tail (loopAcc (acc := fun a i => .list ((vs a).drop i)) fr)).congr
      fun q _ => by rw [List.tail_drop]
  exact SB.fold (count := ke) (init := xe) k (fun a i => .list ((vs a).drop i))
    hk (hx.congr fun _ _ => by simp) hstep

/-- The element at a position inside the list. -/
def nthE (xe ie : Expr F) : Expr F := .op .head [dropE ie xe]

theorem nth {xe ie : Expr F} {i : C → ℕ} {vs : C → List V} {v : C → V}
    (hx : SB P μ D R env xe (fun a => .list (vs a)))
    (hi : SN P μ D R env ie i)
    (hv : ∀ a, D a → (vs a)[i a]? = some (v a)) :
    SB P μ D R env (nthE xe ie) v := by
  have h := drop hi hx
  have h' : SB P μ D R env (dropE ie xe)
      (fun a => .list (v a :: (vs a).drop (i a + 1))) :=
    h.congr fun a ha => by
      have e := hv a ha
      rw [List.getElem?_eq_some_iff] at e
      obtain ⟨hl, e⟩ := e
      rw [List.drop_eq_getElem_cons hl, e]
  exact SB.head h'

/-- The element at a position, or a default outside the list. -/
def getDE (xe ie de : Expr F) : Expr F :=
  .ite (.op .isNil [dropE ie xe]) de (nthE xe ie)

theorem getD {α : Type} {enc : α → V} {xe ie de : Expr F} {i : C → ℕ}
    {xs : C → List α} {d : C → α}
    (hx : SB P μ D R env xe (fun a => .list ((xs a).map enc)))
    (hi : SN P μ D R env ie i)
    (hd : SB P μ D R env de (fun a => enc (d a))) :
    SB P μ D R env (getDE xe ie de) (fun a => enc ((xs a)[i a]?.getD (d a))) := by
  have hdrop := drop hi hx
  have hc : SN P μ D R env (.op .isNil [dropE ie xe])
      (fun a => if (xs a).length ≤ i a then 1 else 0) :=
    (isNil hdrop).congr fun a _ => by
      simp only [List.isEmpty_iff, List.drop_eq_nil_iff, List.length_map]
  have hy : SB P μ (fun a => D a ∧ (xs a).length ≤ i a) R env de
      (fun a => enc (d a)) := hd.restrict fun _ h => h.1
  have pi : ∀ a, D a ∧ ¬(xs a).length ≤ i a → i a < (xs a).length :=
    fun a h => by omega
  have hn : SB P μ (fun a => D a ∧ ¬(xs a).length ≤ i a) R env (nthE xe ie)
      (fun a => enc ((xs a)[i a]?.getD (d a))) := by
    refine nth (vs := fun a => (xs a).map enc) (hx.restrict fun _ h => h.1)
      (hi.restrict fun _ h => h.1) fun a ha => ?_
    have := pi a ha
    simp [this]
  refine (SB.ite (fun a => (xs a).length ≤ i a) hc hy hn).congr fun a _ => ?_
  by_cases h : (xs a).length ≤ i a
  · simp [h]
  · simp [h]

theorem len (f : F) (hb : P.body f = lengthBody f) (ha : P.arity f = 1)
    {xe : Expr F} {vs : C → List V}
    (hx : SB P μ D R env xe (fun a => .list (vs a))) :
    SN P μ D R env (.call f [xe]) (fun a => (vs a).length) := by
  have pv := hx.vsize
  have pW : Poly μ D (fun a => valuesSize (vs a)) :=
    pv.mono fun a _ => by rw [sizeList]; omega
  have pl : Poly μ D (fun a => (vs a).length) :=
    pW.mono fun a _ => Runtime.valuesSize_ge_length _
  have pf : Poly μ D (fun a => frameSize [V.list (vs a)]) :=
    (pv.add (Poly.const 1)).mono fun a _ => by
      simp only [frameSize, List.length_cons, List.length_nil, sizeCons, sizeNil]
      omega
  refine SB.call (SB.cons_list hx (SB.nil_list hx.frame)) (fun _ _ => by simp [ha]) ?_
  rw [hb]
  refine ⟨pf, SN.mk' (pl.mono fun a _ => Nat.size_le.mpr Nat.lt_two_pow_self),
    fun a => lengthSpace (vs a).length (valuesSize (vs a)),
    (((pl.mul (pW.add (Poly.const 20))).add ((Poly.const 4).mul pW)).add
      ((Poly.const 3).mul pl)).add (Poly.const 40),
    fun a _ => ⟨10 * ((vs a).length + 1),
      (length_evalB (P := P) f hb ha (vs a) _ le_rfl).mono le_rfl
        (Nat.le_add_right _ _)⟩⟩

theorem size_list_le (l : List V) (B : ℕ) (h : ∀ v ∈ l, V.size v ≤ B) :
    V.size (.list l) ≤ 2 + l.length * B := by
  rw [sizeList]
  have : valuesSize l ≤ l.length * B := by
    induction l with
    | nil => simp [sizeNil]
    | cons x l ih =>
        have hx := h x (by simp)
        have := ih fun y hy => h y (by simp [hy])
        simp only [sizeCons, List.length_cons, Nat.add_mul, one_mul]
        omega
  omega

/-- Recursion of polynomial depth.  `step` proves the body once, assuming that
every strictly shallower call runs within the reserve carried in the context. -/
theorem recursion {A : Type} (f : F) (arg : A → List V) (res : A → V)
    (μ : A → ℕ) (D : A → Prop) (depth : A → ℕ) (hdepth : Poly μ D depth)
    (step : SB P (fun q : A × ℕ => μ q.1)
      (fun q => D q.1 ∧ ∀ b, D b → μ b ≤ μ q.1 → depth b < depth q.1 →
        ∃ T, EvalB P (arg b) (P.body f) (res b) T q.2)
      (fun q => q.2) (fun q => arg q.1) (P.body f) (fun q => res q.1)) :
    ∃ S : A → ℕ, Poly μ D S ∧
      ∀ a, D a → ∃ T, EvalB P (arg a) (P.body f) (res a) T (S a) := by
  obtain ⟨S0, ⟨c, d, hS0⟩, run⟩ := step.run
  refine ⟨fun a => (depth a + 1) * (c * (μ a + 1) ^ d),
    (hdepth.add (Poly.const 1)).mul
      (⟨c, d, fun _ _ => le_rfl⟩ : Poly μ D (fun a => c * (μ a + 1) ^ d)), ?_⟩
  suffices ∀ n a, D a → depth a = n →
      ∃ T, EvalB P (arg a) (P.body f) (res a) T ((n + 1) * (c * (μ a + 1) ^ d)) from
    fun a ha => this _ a ha rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro a ha hn
      set r := n * (c * (μ a + 1) ^ d) with hr
      have hD : D a ∧ ∀ b, D b → μ b ≤ μ a → depth b < depth a →
          ∃ T, EvalB P (arg b) (P.body f) (res b) T r := by
        refine ⟨ha, fun b hb hμ hlt => ?_⟩
        obtain ⟨T, h⟩ := ih (depth b) (hn ▸ hlt) b hb rfl
        refine ⟨T, h.mono le_rfl ?_⟩
        exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (by omega) _))
      obtain ⟨T, h⟩ := run (a, r) hD
      refine ⟨T, h.mono le_rfl ?_⟩
      have := hS0 (a, r) hD
      dsimp only at this ⊢
      rw [Nat.add_mul, one_mul, ← hr]
      omega

/-- `(List.range N).foldr h z`, computed from the back. -/
theorem foldr {α : Type} {enc : α → V} {ne ze body : Expr F} {N : C → ℕ}
    {h : C → ℕ → α → α} {z : C → α}
    (hN : SN P μ D R env ne N)
    (hz : SB P μ D R env ze (fun a => enc (z a)))
    (pacc : Poly (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < N q.1)
      (fun q => V.size (enc ((List.range' (N q.1 - q.2) q.2).foldr (h q.1) (z q.1)))))
    (hbody : Poly (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < N q.1)
        (fun q => frameSize (.nat q.2 ::
          enc ((List.range' (N q.1 - q.2) q.2).foldr (h q.1) (z q.1)) :: env q.1)) →
      SB P (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < N q.1) (fun q => R q.1)
        (fun q => .nat q.2 ::
          enc ((List.range' (N q.1 - q.2) q.2).foldr (h q.1) (z q.1)) :: env q.1)
        body (fun q => enc (h q.1 (N q.1 - q.2 - 1)
          ((List.range' (N q.1 - q.2) q.2).foldr (h q.1) (z q.1))))) :
    SB P μ D R env (.fold ne ze body)
      (fun a => enc ((List.range (N a)).foldr (h a) (z a))) := by
  have fr := loopFrame
    (acc := fun a i => enc ((List.range' (N a - i) i).foldr (h a) (z a)))
    hz.frame hN.sizeP pacc
  have hstep := (hbody fr).congr
    (val' := fun q => enc ((List.range' (N q.1 - (q.2 + 1)) (q.2 + 1)).foldr
      (h q.1) (z q.1))) fun q hq => by
    have e : N q.1 - (q.2 + 1) = N q.1 - q.2 - 1 := by omega
    have e' : N q.1 - q.2 - 1 + 1 = N q.1 - q.2 := by omega
    rw [List.range'_succ, e, e', List.foldr_cons]
  refine (SB.fold (count := ne) (init := ze) N
    (fun a i => enc ((List.range' (N a - i) i).foldr (h a) (z a)))
    hN (hz.congr fun a _ => by simp) hstep).congr fun a _ => ?_
  rw [Nat.sub_self, List.range_eq_range']

end SB

end RegisterAutomata.PSpace.Lang
