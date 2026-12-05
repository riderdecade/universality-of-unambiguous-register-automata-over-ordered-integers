import RegisterAutomata.PSpace.Membership.Program

/-! Combinators of the polynomial-space class specialised to the decider. -/

namespace RegisterAutomata.PSpace.Mem

open RegisterAutomata.PSpace
open RegisterAutomata.PSpace.Lang
open RegisterAutomata.PSpace.Lang.Lib
open RegisterAutomata.PSpace.Lang.Examples

variable {C : Type} {μ : C → ℕ} {D : C → Prop} {R : C → ℕ} {env : C → List V}

abbrev MB (μ : C → ℕ) (D : C → Prop) (R : C → ℕ) (env : C → List V) (e : E)
    (val : C → V) : Prop := SB Dec μ D R env e val

abbrev MN (μ : C → ℕ) (D : C → Prop) (R : C → ℕ) (env : C → List V) (e : E)
    (n : C → ℕ) : Prop := SB Dec μ D R env e (fun a => .nat (n a))

/-- `e` computes the truth value of `p`. -/
abbrev MP (μ : C → ℕ) (D : C → Prop) (R : C → ℕ) (env : C → List V) (e : E)
    (p : C → Prop) [DecidablePred p] : Prop :=
  SB Dec μ D R env e (fun a => .nat (if p a then 1 else 0))

/-! ### Calls -/

theorem frameOf {es : List E} {vals : C → List V} (h : SBL Dec μ D R env es vals)
    (n : ℕ) (hn : ∀ a, (vals a).length = n) :
    Poly μ D (fun a => frameSize (vals a)) :=
  (h.vsize.add (Poly.const n)).mono fun a _ => by
    simp only [frameSize, hn a]
    omega

theorem mcall (f : MF) {es : List E} {vals : C → List V} {w : C → V}
    (h : SBL Dec μ D R env es vals) (n : ℕ) (hn : ∀ a, (vals a).length = n)
    (har : arity f = n)
    (hb : Poly μ D (fun a => frameSize (vals a)) → SB Dec μ D R vals (body f) w) :
    SB Dec μ D R env (.call f es) w :=
  SB.call h (fun a _ => (hn a).trans har.symm) (hb (frameOf h n hn))

theorem args1 {e1 : E} {x1 : C → V} (h1 : MB μ D R env e1 x1) :
    SBL Dec μ D R env [e1] (fun a => [x1 a]) :=
  SB.cons_list h1 (SB.nil_list h1.frame)

theorem args2 {e1 e2 : E} {x1 x2 : C → V} (h1 : MB μ D R env e1 x1)
    (h2 : MB μ D R env e2 x2) :
    SBL Dec μ D R env [e1, e2] (fun a => [x1 a, x2 a]) :=
  SB.cons_list h1 (args1 h2)

theorem args3 {e1 e2 e3 : E} {x1 x2 x3 : C → V} (h1 : MB μ D R env e1 x1)
    (h2 : MB μ D R env e2 x2) (h3 : MB μ D R env e3 x3) :
    SBL Dec μ D R env [e1, e2, e3] (fun a => [x1 a, x2 a, x3 a]) :=
  SB.cons_list h1 (args2 h2 h3)

theorem args4 {e1 e2 e3 e4 : E} {x1 x2 x3 x4 : C → V} (h1 : MB μ D R env e1 x1)
    (h2 : MB μ D R env e2 x2) (h3 : MB μ D R env e3 x3)
    (h4 : MB μ D R env e4 x4) :
    SBL Dec μ D R env [e1, e2, e3, e4] (fun a => [x1 a, x2 a, x3 a, x4 a]) :=
  SB.cons_list h1 (args3 h2 h3 h4)

theorem args5 {e1 e2 e3 e4 e5 : E} {x1 x2 x3 x4 x5 : C → V}
    (h1 : MB μ D R env e1 x1) (h2 : MB μ D R env e2 x2)
    (h3 : MB μ D R env e3 x3) (h4 : MB μ D R env e4 x4)
    (h5 : MB μ D R env e5 x5) :
    SBL Dec μ D R env [e1, e2, e3, e4, e5]
      (fun a => [x1 a, x2 a, x3 a, x4 a, x5 a]) :=
  SB.cons_list h1 (args4 h2 h3 h4 h5)

theorem call1 (f : MF) {e1 : E} {x1 w : C → V} (h1 : MB μ D R env e1 x1)
    (har : arity f = 1)
    (hb : Poly μ D (fun a => frameSize [x1 a]) →
      MB μ D R (fun a => [x1 a]) (body f) w) :
    MB μ D R env (c1 f e1) w :=
  mcall f (args1 h1) 1 (fun _ => rfl) har hb

theorem call2 (f : MF) {e1 e2 : E} {x1 x2 w : C → V} (h1 : MB μ D R env e1 x1)
    (h2 : MB μ D R env e2 x2) (har : arity f = 2)
    (hb : Poly μ D (fun a => frameSize [x1 a, x2 a]) →
      MB μ D R (fun a => [x1 a, x2 a]) (body f) w) :
    MB μ D R env (c2 f e1 e2) w :=
  mcall f (args2 h1 h2) 2 (fun _ => rfl) har hb

theorem call3 (f : MF) {e1 e2 e3 : E} {x1 x2 x3 w : C → V}
    (h1 : MB μ D R env e1 x1) (h2 : MB μ D R env e2 x2)
    (h3 : MB μ D R env e3 x3) (har : arity f = 3)
    (hb : Poly μ D (fun a => frameSize [x1 a, x2 a, x3 a]) →
      MB μ D R (fun a => [x1 a, x2 a, x3 a]) (body f) w) :
    MB μ D R env (c3 f e1 e2 e3) w :=
  mcall f (args3 h1 h2 h3) 3 (fun _ => rfl) har hb

theorem call4 (f : MF) {e1 e2 e3 e4 : E} {x1 x2 x3 x4 w : C → V}
    (h1 : MB μ D R env e1 x1) (h2 : MB μ D R env e2 x2)
    (h3 : MB μ D R env e3 x3) (h4 : MB μ D R env e4 x4) (har : arity f = 4)
    (hb : Poly μ D (fun a => frameSize [x1 a, x2 a, x3 a, x4 a]) →
      MB μ D R (fun a => [x1 a, x2 a, x3 a, x4 a]) (body f) w) :
    MB μ D R env (c4 f e1 e2 e3 e4) w :=
  mcall f (args4 h1 h2 h3 h4) 4 (fun _ => rfl) har hb

theorem call5 (f : MF) {e1 e2 e3 e4 e5 : E} {x1 x2 x3 x4 x5 w : C → V}
    (h1 : MB μ D R env e1 x1) (h2 : MB μ D R env e2 x2)
    (h3 : MB μ D R env e3 x3) (h4 : MB μ D R env e4 x4)
    (h5 : MB μ D R env e5 x5) (har : arity f = 5)
    (hb : Poly μ D (fun a => frameSize [x1 a, x2 a, x3 a, x4 a, x5 a]) →
      MB μ D R (fun a => [x1 a, x2 a, x3 a, x4 a, x5 a]) (body f) w) :
    MB μ D R env (c5 f e1 e2 e3 e4 e5) w :=
  mcall f (args5 h1 h2 h3 h4 h5) 5 (fun _ => rfl) har hb

theorem _root_.RegisterAutomata.PSpace.Lang.SBL.ofEq {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {es : List (Expr F)} {vals vals' : C → List V}
    (h : SBL P μ D R env es vals) (hv : ∀ a, D a → vals a = vals' a) :
    SBL P μ D R env es vals' := by
  obtain ⟨S, hS, he⟩ := h.run
  refine ⟨h.frame, h.vsize.mono fun a ha => by rw [hv a ha], S, hS, fun a ha => ?_⟩
  rw [← hv a ha]
  exact he a ha

/-- The `i`-th entry of a literal environment. -/
theorem vr {vals : C → List V} {w : C → V} (pf : Poly μ D (fun a => frameSize (vals a)))
    (i : ℕ) (h : ∀ a, (vals a)[i]? = some (w a)) : MB μ D R vals (v i) w :=
  SB.var pf fun a _ => h a

/-! ### Constructors -/

theorem frame {e : E} {w : C → V} (h : MB μ D R env e w) :
    Poly μ D (fun a => frameSize (env a)) := h.frame

theorem mN (n : ℕ) (pf : Poly μ D (fun a => frameSize (env a))) :
    MN μ D R env (N n) (fun _ => n) := SN.lit n pf

theorem mnil (pf : Poly μ D (fun a => frameSize (env a))) :
    MB μ D R env nilE (fun _ => .list []) :=
  SB.op (SB.nil_list pf) (fun _ _ => by simp [Runtime.AllowedOp])
    (fun _ _ => by simp [evalOp])

theorem mcons {e l : E} {x : C → V} {xs : C → List V} (h : MB μ D R env e x)
    (hl : MB μ D R env l (fun a => .list (xs a))) :
    MB μ D R env (consE e l) (fun a => .list (x a :: xs a)) := SB.cons h hl

theorem mlist1 {e : E} {x : C → V} (h : MB μ D R env e x) :
    MB μ D R env (list1 e) (fun a => .list [x a]) := mcons h (mnil h.frame)

theorem mlist2 {e1 e2 : E} {x1 x2 : C → V} (h1 : MB μ D R env e1 x1)
    (h2 : MB μ D R env e2 x2) :
    MB μ D R env (list2 e1 e2) (fun a => .list [x1 a, x2 a]) :=
  mcons h1 (mlist1 h2)

theorem mlist3 {e1 e2 e3 : E} {x1 x2 x3 : C → V} (h1 : MB μ D R env e1 x1)
    (h2 : MB μ D R env e2 x2) (h3 : MB μ D R env e3 x3) :
    MB μ D R env (list3 e1 e2 e3) (fun a => .list [x1 a, x2 a, x3 a]) :=
  mcons h1 (mlist2 h2 h3)

theorem mlist5 {e1 e2 e3 e4 e5 : E} {x1 x2 x3 x4 x5 : C → V}
    (h1 : MB μ D R env e1 x1) (h2 : MB μ D R env e2 x2)
    (h3 : MB μ D R env e3 x3) (h4 : MB μ D R env e4 x4)
    (h5 : MB μ D R env e5 x5) :
    MB μ D R env (list5 e1 e2 e3 e4 e5)
      (fun a => .list [x1 a, x2 a, x3 a, x4 a, x5 a]) :=
  mcons h1 (mcons h2 (mlist3 h3 h4 h5))

theorem mhead {e : E} {x : C → V} {xs : C → List V}
    (h : MB μ D R env e (fun a => .list (x a :: xs a))) :
    MB μ D R env (headE e) x := SB.head h

theorem mtail {e : E} {xs : C → List V} (h : MB μ D R env e (fun a => .list (xs a))) :
    MB μ D R env (tailE e) (fun a => .list (xs a).tail) := SB.tail h

theorem misNil {e : E} {xs : C → List V} (h : MB μ D R env e (fun a => .list (xs a))) :
    MP μ D R env (isNilE e) (fun a => (xs a) = []) :=
  (SB.isNil h).congr fun a _ => by simp [List.isEmpty_iff]

theorem fld0 {e : E} {x : C → V} {xs : C → List V}
    (h : MB μ D R env e (fun a => .list (x a :: xs a))) :
    MB μ D R env (f0 e) x := SB.fld 0 h fun _ _ => rfl

theorem fld1 {e : E} {x y : C → V} {xs : C → List V}
    (h : MB μ D R env e (fun a => .list (x a :: y a :: xs a))) :
    MB μ D R env (f1 e) y := SB.fld 1 h fun _ _ => rfl

theorem fld2 {e : E} {x y z : C → V} {xs : C → List V}
    (h : MB μ D R env e (fun a => .list (x a :: y a :: z a :: xs a))) :
    MB μ D R env (f2 e) z := SB.fld 2 h fun _ _ => rfl

theorem fld3 {e : E} {x y z u : C → V} {xs : C → List V}
    (h : MB μ D R env e (fun a => .list (x a :: y a :: z a :: u a :: xs a))) :
    MB μ D R env (f3 e) u := SB.fld 3 h fun _ _ => rfl

theorem fld4 {e : E} {x y z u t : C → V} {xs : C → List V}
    (h : MB μ D R env e (fun a => .list (x a :: y a :: z a :: u a :: t a :: xs a))) :
    MB μ D R env (f4 e) t := SB.fld 4 h fun _ _ => rfl

theorem mlet {e b : E} {x w : C → V} (h : MB μ D R env e x)
    (hb : Poly μ D (fun a => frameSize (x a :: env a)) →
      MB μ D R (fun a => x a :: env a) b w) :
    MB μ D R env (letE e b) w := SB.letE h (hb (SB.env_cons h))

/-! ### Arithmetic -/

variable {e1 e2 : E} {x y : C → ℕ}

theorem madd (h1 : MN μ D R env e1 x) (h2 : MN μ D R env e2 y) :
    MN μ D R env (addX e1 e2) (fun a => x a + y a) := SN.add MF.add rfl rfl h1 h2

theorem msub (h1 : MN μ D R env e1 x) (h2 : MN μ D R env e2 y) :
    MN μ D R env (subX e1 e2) (fun a => x a - y a) := SN.sub MF.sub rfl rfl h1 h2

theorem mmul (h1 : MN μ D R env e1 x) (h2 : MN μ D R env e2 y) :
    MN μ D R env (mulX e1 e2) (fun a => x a * y a) := SN.mul MF.mul rfl rfl h1 h2

theorem mdiv (h1 : MN μ D R env e1 x) (h2 : MN μ D R env e2 y)
    (hy : ∀ a, D a → 0 < y a) :
    MN μ D R env (divX e1 e2) (fun a => x a / y a) :=
  SN.div MF.divmod rfl rfl h1 h2 hy

theorem mmod (h1 : MN μ D R env e1 x) (h2 : MN μ D R env e2 y)
    (hy : ∀ a, D a → 0 < y a) :
    MN μ D R env (modX e1 e2) (fun a => x a % y a) :=
  SN.mod MF.divmod rfl rfl h1 h2 hy

theorem msucc (h : MN μ D R env e1 x) :
    MN μ D R env (succE e1) (fun a => x a + 1) := SN.succ h

theorem mpred (h : MN μ D R env e1 x) :
    MN μ D R env (predE e1) (fun a => x a - 1) := SN.pred h

theorem misZero (h : MN μ D R env e1 x) : MP μ D R env (isZ e1) (fun a => x a = 0) :=
  SN.isZero h

theorem mnz (h : MN μ D R env e1 x) : MP μ D R env (nzX e1) (fun a => x a ≠ 0) :=
  (misZero (misZero h)).congr fun a _ => by
    by_cases h : x a = 0 <;> simp [h]

theorem meq (h1 : MN μ D R env e1 x) (h2 : MN μ D R env e2 y) :
    MP μ D R env (eqX e1 e2) (fun a => x a = y a) :=
  (misZero (madd (msub h1 h2) (msub h2 h1))).congr fun a _ => by
    have : (x a - y a + (y a - x a) = 0) ↔ x a = y a := by omega
    simp only [this]

theorem mlt (h1 : MN μ D R env e1 x) (h2 : MN μ D R env e2 y) :
    MP μ D R env (ltX e1 e2) (fun a => x a < y a) :=
  (mnz (msub h2 h1)).congr fun a _ => by
    have : (y a - x a ≠ 0) ↔ x a < y a := by omega
    simp only [this]

theorem mle (h1 : MN μ D R env e1 x) (h2 : MN μ D R env e2 y) :
    MP μ D R env (leX e1 e2) (fun a => x a ≤ y a) :=
  (misZero (msub h1 h2)).congr fun a _ => by
    have : (x a - y a = 0) ↔ x a ≤ y a := by omega
    simp only [this]

/-- Branch on a computed truth value. -/
theorem mite {c t f : E} {v1 v2 : C → V} {p : C → Prop} [DecidablePred p]
    (hc : MP μ D R env c p)
    (hy : MB μ (fun a => D a ∧ p a) R env t v1)
    (hn : MB μ (fun a => D a ∧ ¬p a) R env f v2) :
    MB μ D R env (iteE c t f) (fun a => if p a then v1 a else v2 a) :=
  SB.ite p hc hy hn

theorem mand {c d : E} {p q : C → Prop} [DecidablePred p] [DecidablePred q]
    (hp : MP μ D R env c p) (hq : MP μ (fun a => D a ∧ p a) R env d q) :
    MP μ D R env (andX c d) (fun a => p a ∧ q a) :=
  (mite hp hq (mN 0 (hp.frame.restrict fun _ h => h.1))).congr fun a _ => by
    by_cases h : p a <;> simp [h]

theorem mor {c d : E} {p q : C → Prop} [DecidablePred p] [DecidablePred q]
    (hp : MP μ D R env c p) (hq : MP μ (fun a => D a ∧ ¬p a) R env d q) :
    MP μ D R env (orX c d) (fun a => p a ∨ q a) :=
  (mite hp (mN 1 (hp.frame.restrict fun _ h => h.1)) hq).congr fun a _ => by
    by_cases h : p a <;> simp [h]

/-- Restrict the domain. -/
theorem res {e : E} {w : C → V} (h : MB μ D R env e w) {D' : C → Prop}
    (hD : ∀ a, D' a → D a) : MB μ D' R env e w := h.restrict hD

/-! ### Lists -/

theorem mlen {e : E} {xs : C → List V} (h : MB μ D R env e (fun a => .list (xs a))) :
    MN μ D R env (lenX e) (fun a => (xs a).length) := SB.len MF.len rfl rfl h

theorem mlenMap {α : Type} {enc : α → V} {e : E} {xs : C → List α}
    (h : MB μ D R env e (fun a => .list ((xs a).map enc))) :
    MN μ D R env (lenX e) (fun a => (xs a).length) :=
  (mlen h).congr fun a _ => by simp [List.length_map]

theorem mnth {α : Type} {enc : α → V} {xe ie : E} {xs : C → List α} {i : C → ℕ}
    {w : C → α}
    (hx : MB μ D R env xe (fun a => .list ((xs a).map enc)))
    (hi : MN μ D R env ie i) (h : ∀ a, D a → (xs a)[i a]? = some (w a)) :
    MB μ D R env (nthX xe ie) (fun a => enc (w a)) :=
  SB.nth (vs := fun a => (xs a).map enc) hx hi fun a ha => by simp [h a ha]

theorem mgetD {α : Type} {enc : α → V} {xe ie de : E} {xs : C → List α}
    {i : C → ℕ} {d : C → α}
    (hx : MB μ D R env xe (fun a => .list ((xs a).map enc)))
    (hi : MN μ D R env ie i) (hd : MB μ D R env de (fun a => enc (d a))) :
    MB μ D R env (getDX xe ie de) (fun a => enc ((xs a)[i a]?.getD (d a))) :=
  SB.getD hx hi hd

/-! ### Loops -/

/-- The context of a loop body. -/
abbrev Lμ (μ : C → ℕ) : C × ℕ → ℕ := fun q => μ q.1
abbrev LD (D : C → Prop) (n : C → ℕ) : C × ℕ → Prop := fun q => D q.1 ∧ q.2 < n q.1
abbrev LR (R : C → ℕ) : C × ℕ → ℕ := fun q => R q.1
abbrev Lenv (env : C → List V) (acc : C → ℕ → V) : C × ℕ → List V :=
  fun q => .nat q.2 :: acc q.1 q.2 :: env q.1

theorem mfold {ne ie be : E} (n : C → ℕ) (acc : C → ℕ → V)
    (hn : MN μ D R env ne n)
    (hi : MB μ D R env ie (fun a => acc a 0))
    (pacc : Poly (Lμ μ) (LD D n) (fun q => V.size (acc q.1 q.2)))
    (hb : Poly (Lμ μ) (LD D n) (fun q => frameSize (Lenv env acc q)) →
      MB (Lμ μ) (LD D n) (LR R) (Lenv env acc) be (fun q => acc q.1 (q.2 + 1))) :
    MB μ D R env (.fold ne ie be) (fun a => acc a (n a)) :=
  SB.fold (count := ne) (init := ie) n acc hn hi
    (hb (SB.loopFrame hi.frame (SN.sizeP hn) pacc))

/-- An outer value seen from a loop body. -/
theorem lv {acc : C → ℕ → V} {n : C → ℕ} {w : C → V}
    (fr : Poly (Lμ μ) (LD D n) (fun q => frameSize (Lenv env acc q)))
    (i : ℕ) (h : ∀ a, (env a)[i]? = some (w a)) :
    MB (Lμ μ) (LD D n) (LR R) (Lenv env acc) (v (i + 2)) (fun q => w q.1) :=
  vr fr (i + 2) fun q => by simpa using h q.1

theorem lc {acc : C → ℕ → V} {n : C → ℕ}
    (fr : Poly (Lμ μ) (LD D n) (fun q => frameSize (Lenv env acc q))) :
    MN (Lμ μ) (LD D n) (LR R) (Lenv env acc) (v 0) (fun q => q.2) :=
  vr fr 0 fun _ => rfl

theorem la {acc : C → ℕ → V} {n : C → ℕ}
    (fr : Poly (Lμ μ) (LD D n) (fun q => frameSize (Lenv env acc q))) :
    MB (Lμ μ) (LD D n) (LR R) (Lenv env acc) (v 1) (fun q => acc q.1 q.2) :=
  vr fr 1 fun _ => rfl

/-- Lift a polynomial bound into a loop. -/
theorem lp {f : C → ℕ} (h : Poly μ D f) (n : C → ℕ) :
    Poly (Lμ μ) (LD D n) (fun q => f q.1) :=
  h.comap (fun q : C × ℕ => q.1) fun _ h => h.1

/-- `(List.range n).foldr h z`, where the index in the body is `revX`. -/
theorem mfoldr {α : Type} {enc : α → V} {ne ze be : E} {n : C → ℕ}
    {h : C → ℕ → α → α} {z : C → α}
    (hn : MN μ D R env ne n)
    (hz : MB μ D R env ze (fun a => enc (z a)))
    (pacc : Poly (Lμ μ) (LD D n)
      (fun q => V.size (enc ((List.range' (n q.1 - q.2) q.2).foldr (h q.1) (z q.1)))))
    (hb : Poly (Lμ μ) (LD D n) (fun q => frameSize (Lenv env
          (fun a i => enc ((List.range' (n a - i) i).foldr (h a) (z a))) q)) →
      MB (Lμ μ) (LD D n) (LR R)
        (Lenv env (fun a i => enc ((List.range' (n a - i) i).foldr (h a) (z a)))) be
        (fun q => enc (h q.1 (n q.1 - q.2 - 1)
          ((List.range' (n q.1 - q.2) q.2).foldr (h q.1) (z q.1))))) :
    MB μ D R env (.fold ne ze be) (fun a => enc ((List.range (n a)).foldr (h a) (z a))) :=
  SB.foldr hn hz pacc hb

/-- The reversed loop index, given the bound as seen inside the loop. -/
theorem mrev {acc : C → ℕ → V} {n : C → ℕ} {ne : E}
    (fr : Poly (Lμ μ) (LD D n) (fun q => frameSize (Lenv env acc q)))
    (hn : MN (Lμ μ) (LD D n) (LR R) (Lenv env acc) ne (fun q => n q.1)) :
    MN (Lμ μ) (LD D n) (LR R) (Lenv env acc) (revX ne) (fun q => n q.1 - q.2 - 1) :=
  mpred (msub hn (lc fr))

/-! ### Recursive arithmetic helpers -/

theorem size_pow_le (b e : ℕ) : (b ^ e).size ≤ e * b.size + 1 := by
  rw [Nat.size_le]
  have h : b ^ e ≤ (2 ^ b.size) ^ e := Nat.pow_le_pow_left (Nat.lt_size_self b).le _
  rw [← pow_mul, Nat.mul_comm] at h
  exact lt_of_le_of_lt h (Nat.pow_lt_pow_right (by omega) (by omega))

theorem sizeNatP {f : C → ℕ} (h : Poly μ D (fun a => (f a).size)) :
    Poly μ D (fun a => V.size (.nat (f a))) := SN.mk' h

/-- Powers with a polynomially bounded exponent. -/
theorem mpow {b e : E} {x y : C → ℕ} (h1 : MN μ D R env b x)
    (h2 : MN μ D R env e y) (hy : Poly μ D y) :
    MN μ D R env (powX b e) (fun a => x a ^ y a) := by
  refine call2 .pow h1 h2 rfl fun pf => ?_
  have vb : MN μ D R (fun a => [.nat (x a), .nat (y a)]) (v 0) x :=
    vr pf 0 fun _ => rfl
  have ve : MN μ D R (fun a => [.nat (x a), .nat (y a)]) (v 1) y :=
    vr pf 1 fun _ => rfl
  have pacc : Poly (Lμ μ) (LD D y) (fun q => V.size (.nat (x q.1 ^ q.2))) := by
    refine sizeNatP (Poly.mono (((lp hy y).mul (lp (SN.sizeP h1) y)).add (Poly.const 1))
      fun q hq => ?_)
    exact (size_pow_le _ _).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hq.2.le) 1)
  show MB μ D R _ powBody _
  refine mfold y (fun a i => .nat (x a ^ i)) ve
    ((mN 1 pf).congr fun _ _ => by simp) pacc fun fr => ?_
  exact (mmul (la fr) (lv (w := fun a => .nat (x a)) fr 0 fun _ => rfl)).congr
    fun q _ => by rw [pow_succ]

theorem size_factorial_le (n : ℕ) : n.factorial.size ≤ n * n.size + 1 := by
  have h : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
  exact (Nat.size_le_size h).trans (size_pow_le n n)

/-- Factorials of polynomially bounded numbers. -/
theorem mfact {e : E} {x : C → ℕ} (h : MN μ D R env e x) (hx : Poly μ D x) :
    MN μ D R env (c1 .fact e) (fun a => (x a).factorial) := by
  refine call1 .fact h rfl fun pf => ?_
  have vn : MN μ D R (fun a => [.nat (x a)]) (v 0) x := vr pf 0 fun _ => rfl
  have pacc : Poly (Lμ μ) (LD D x) (fun q => V.size (.nat q.2.factorial)) := by
    refine sizeNatP (Poly.mono (((lp hx x).mul (lp (SN.sizeP h) x)).add (Poly.const 1))
      fun q hq => ?_)
    exact (size_factorial_le _).trans (Nat.add_le_add_right
      (Nat.mul_le_mul hq.2.le (Nat.size_le_size hq.2.le)) 1)
  show MB μ D R _ factBody _
  refine mfold x (fun _ i => .nat i.factorial) vn
    ((mN 1 pf).congr fun _ _ => by simp) pacc fun fr => ?_
  exact (mmul (la fr) (msucc (lc fr))).congr fun q _ => by
    rw [Nat.factorial_succ, Nat.mul_comm]

end RegisterAutomata.PSpace.Mem
