import RegisterAutomata.PSpace.Lang.PolyClass
import RegisterAutomata.PSpace.Lang.Runtime.AllowedExpr

/-!
Bit-string emitters.

An emitter is a source expression transformer: given an expression for the bit
list built so far, it builds the expression for a piece of output prepended to
that list.  Concatenation is function composition, and every rule below carries
the polynomial bounds and the microcode restriction, so an encoder only has to
be shown to produce the right bits.
-/

namespace RegisterAutomata.PSpace.Lang

open RegisterAutomata.PSpace
open RegisterAutomata.PSpace.Lang.Examples
open RegisterAutomata.PSpace.Lang.Lib
open RegisterAutomata.PSpace.Lang.Runtime

variable {C : Type} {F : Type} [Fintype F] [DecidableEq F] {P : Program F}
  {μ : C → ℕ} {D : C → Prop} {env : C → List V}

namespace Poly

theorem comap {C' : Type} {f : C → ℕ} (hf : Poly μ D f) (g : C' → C)
    {D' : C' → Prop} (h : ∀ b, D' b → D (g b)) :
    Poly (fun b => μ (g b)) D' (fun b => f (g b)) := by
  obtain ⟨c, d, hc⟩ := hf
  exact ⟨c, d, fun b hb => hc (g b) (h b hb)⟩

theorem restrict {f : C → ℕ} (hf : Poly μ D f) {D' : C → Prop}
    (h : ∀ a, D' a → D a) : Poly μ D' f := by
  obtain ⟨c, d, hc⟩ := hf
  exact ⟨c, d, fun a ha => hc a (h a ha)⟩

end Poly

namespace PB

theorem restrict {e : Expr F} {val : C → V} (h : PB P μ D env e val)
    {D' : C → Prop} (hD : ∀ a, D' a → D a) : PB P μ D' env e val := by
  obtain ⟨hf, T, S, hT, hS, he⟩ := h
  exact ⟨hf.restrict hD, T, S, hT.restrict hD, hS.restrict hD,
    fun a ha => he a (hD a ha)⟩

theorem call {f : F} {es : List (Expr F)} {vals : C → List V} {w : C → V}
    (hes : PBL P μ D env es vals)
    (ha : ∀ a, D a → (vals a).length = P.arity f)
    (hb : PB P μ D vals (P.body f) w) : PB P μ D env (.call f es) w := by
  obtain ⟨hf, Ta, Sa, hTa, hSa, h1⟩ := hes
  obtain ⟨_, Tb, Sb, hTb, hSb, h2⟩ := hb
  refine ⟨hf, fun a => Ta a + Tb a + 1,
    fun a => Sa a + Sb a + (frameSize (env a) + 1), (hTa.add hTb).add (Poly.const 1),
    (hSa.add hSb).add (hf.add (Poly.const 1)), fun a had => ?_⟩
  exact EvalB.call (h1 a had) (ha a had) (h2 a had) (by dsimp only; omega)
    (by simp only [savedFrameSize]; omega)

end PB

/-! ### The library program -/

inductive LibFn
  | add | sub | mul | divmod | ones | pay | wn | len
  deriving DecidableEq, Fintype

abbrev EF := Option LibFn

def libBody : LibFn → Expr EF
  | .add => addE 0 1
  | .sub => subE 0 1
  | .mul => mulE 0 1
  | .divmod => divModE 0 1
  | .ones => digitBody onesDigit (some .ones)
  | .pay => digitBody payDigit (some .pay)
  | .wn => writeNatE (some .ones) (some .pay) 1 0
  | .len => lengthBody (some .len)

def encProg (m : Expr EF) : Program EF where
  arity
    | none => 1
    | some .len => 1
    | some _ => 2
  body
    | none => m
    | some f => libBody f
  main := none

theorem libBody_allowed (f : LibFn) : AllowedExpr (libBody f) := by
  cases f <;>
    simp [libBody, addE, subE, mulE, divModE, divStepE, halfE, halfStepE, digitBody, onesDigit,
      payDigit, writeNatE, lengthBody, AllowedExpr, AllowedExprs, AllowedOp]

theorem encProg_allowed (m : Expr EF) (hm : AllowedExpr m) :
    AllowedProgram (encProg m) :=
  allowedProgram_of_bodies _ fun f => by
    cases f with
    | none => exact hm
    | some f => exact libBody_allowed f

variable {m : Expr EF}

/-! ### Polynomially bounded numbers -/

/-- `e` computes the natural number `n`, which is itself polynomially bounded. -/
structure PN (m : Expr EF) (μ : C → ℕ) (D : C → Prop) (env : C → List V)
    (e : Expr EF) (n : C → ℕ) : Prop where
  allowed : AllowedExpr e
  poly : Poly μ D n
  eval : PB (encProg m) μ D env e (fun a => .nat (n a))

namespace PN

theorem env_bound {e : Expr EF} {n : C → ℕ} (h : PN m μ D env e n) :
    Poly μ D (fun a => frameSize (env a)) := h.eval.env_bound

theorem congr {e : Expr EF} {n n' : C → ℕ} (h : PN m μ D env e n)
    (hn : ∀ a, D a → n a = n' a) : PN m μ D env e n' :=
  ⟨h.allowed, h.poly.mono fun a ha => (hn a ha).symm.le,
    h.eval.congr fun a ha => by rw [hn a ha]⟩

theorem restrict {e : Expr EF} {n : C → ℕ} (h : PN m μ D env e n)
    {D' : C → Prop} (hD : ∀ a, D' a → D a) : PN m μ D' env e n :=
  ⟨h.allowed, h.poly.restrict hD, h.eval.restrict hD⟩

theorem var {i : ℕ} {n : C → ℕ} (henv : Poly μ D (fun a => frameSize (env a)))
    (hn : Poly μ D n) (h : ∀ a, D a → (env a)[i]? = some (.nat (n a))) :
    PN m μ D env (.var i) n :=
  ⟨trivial, hn, PB.var henv h⟩

theorem lit (k : ℕ) (henv : Poly μ D (fun a => frameSize (env a))) :
    PN m μ D env (.lit (.nat k)) (fun _ => k) :=
  ⟨trivial, Poly.const k, PB.lit _ henv⟩

/-- The environment of a binary library call. -/
theorem pairEnv {x y : C → ℕ} (hx : Poly μ D x) (hy : Poly μ D y) :
    Poly μ D (fun a => frameSize [V.nat (x a), V.nat (y a)]) :=
  (((hx.size).add (hy.size)).add (Poly.const 4)).mono fun a _ => by
    simp only [frameSize, List.length_cons, List.length_nil, sizeCons, sizeNil,
      sizeNat]
    omega

theorem pairArgs {e1 e2 : Expr EF} {x y : C → ℕ} (h1 : PN m μ D env e1 x)
    (h2 : PN m μ D env e2 y) :
    PBL (encProg m) μ D env [e1, e2] (fun a => [.nat (x a), .nat (y a)]) :=
  PB.cons_list h1.eval (PB.cons_list h2.eval (PB.nil_list h1.env_bound))

def addX (x y : Expr EF) : Expr EF := .call (some .add) [x, y]
def subX (x y : Expr EF) : Expr EF := .call (some .sub) [x, y]
def mulX (x y : Expr EF) : Expr EF := .call (some .mul) [x, y]
def divX (x y : Expr EF) : Expr EF := .op .head [.call (some .divmod) [x, y]]
def modX (x y : Expr EF) : Expr EF :=
  .op .head [.op .tail [.call (some .divmod) [x, y]]]
def eqX (x y : Expr EF) : Expr EF := .op .isZero [addX (subX x y) (subX y x)]
def ltX (x y : Expr EF) : Expr EF := .op .isZero [.op .isZero [subX y x]]

theorem add {e1 e2 : Expr EF} {x y : C → ℕ} (h1 : PN m μ D env e1 x)
    (h2 : PN m μ D env e2 y) : PN m μ D env (addX e1 e2) (fun a => x a + y a) := by
  have px := h1.poly
  have py := h2.poly
  have pf := pairEnv px py
  refine ⟨by simp [addX, AllowedExpr, AllowedExprs, h1.allowed, h2.allowed],
    px.add py, PB.call (pairArgs h1 h2) (fun _ _ => rfl) ?_⟩
  refine ⟨pf, fun a => 3 * y a + 3,
    fun a => addSpace (frameSize [V.nat (x a), V.nat (y a)]) (x a) (y a),
    ((Poly.const 3).mul py).add (Poly.const 3),
    (((Poly.const 2).mul pf).add ((Poly.const 8).mul (px.add py).size)).add
      (Poly.const 20),
    fun a _ => add_evalB rfl rfl⟩

theorem sub {e1 e2 : Expr EF} {x y : C → ℕ} (h1 : PN m μ D env e1 x)
    (h2 : PN m μ D env e2 y) : PN m μ D env (subX e1 e2) (fun a => x a - y a) := by
  have px := h1.poly
  have py := h2.poly
  have pf := pairEnv px py
  have ps : Poly μ D (fun a => (x a).size + (y a).size) := px.size.add py.size
  refine ⟨by simp [subX, AllowedExpr, AllowedExprs, h1.allowed, h2.allowed],
    px.mono (fun _ _ => Nat.sub_le _ _), PB.call (pairArgs h1 h2) (fun _ _ => rfl) ?_⟩
  refine ⟨pf, fun a => 3 * y a + 3,
    fun a => subSpace (frameSize [V.nat (x a), V.nat (y a)])
      ((x a).size + (y a).size),
    ((Poly.const 3).mul py).add (Poly.const 3),
    (((Poly.const 2).mul pf).add ((Poly.const 8).mul ps)).add (Poly.const 20),
    fun a _ => sub_evalB rfl rfl (by omega) (by omega)⟩

theorem mul {e1 e2 : Expr EF} {x y : C → ℕ} (h1 : PN m μ D env e1 x)
    (h2 : PN m μ D env e2 y) : PN m μ D env (mulX e1 e2) (fun a => x a * y a) := by
  have px := h1.poly
  have py := h2.poly
  have pf := pairEnv px py
  have pxy := px.mul py
  have ps : Poly μ D (fun a => (x a).size + (y a).size + (x a * y a).size) :=
    (px.size.add py.size).add pxy.size
  refine ⟨by simp [mulX, AllowedExpr, AllowedExprs, h1.allowed, h2.allowed],
    pxy, PB.call (pairArgs h1 h2) (fun _ _ => rfl) ?_⟩
  refine ⟨pf, fun a => y a * (3 * (x a * y a) + 4) + 3,
    fun a => mulSpace (frameSize [V.nat (x a), V.nat (y a)])
      ((x a).size + (y a).size + (x a * y a).size),
    (py.mul (((Poly.const 3).mul pxy).add (Poly.const 4))).add (Poly.const 3),
    (((Poly.const 3).mul pf).add ((Poly.const 16).mul ps)).add (Poly.const 40),
    fun a _ => mul_evalB rfl rfl (by omega) (by omega) (by omega)⟩

theorem divModPB {e1 e2 : Expr EF} {x y : C → ℕ} (h1 : PN m μ D env e1 x)
    (h2 : PN m μ D env e2 y) (hpos : ∀ a, D a → 0 < y a) :
    PB (encProg m) μ D env (.call (some .divmod) [e1, e2])
      (fun a => qrV (x a) (y a)) := by
  have px := h1.poly
  have py := h2.poly
  have pf := pairEnv px py
  have ps : Poly μ D (fun a => (x a).size + (y a).size) := px.size.add py.size
  refine PB.call (pairArgs h1 h2) (fun _ _ => rfl) ?_
  refine ⟨pf, fun a => x a * (3 * y a + 31) + 3,
    fun a => divSpace (frameSize [V.nat (x a), V.nat (y a)])
      ((x a).size + (y a).size),
    (px.mul (((Poly.const 3).mul py).add (Poly.const 31))).add (Poly.const 3),
    (((Poly.const 6).mul pf).add ((Poly.const 60).mul ps)).add (Poly.const 300),
    fun a ha => divMod_evalB rfl rfl (hpos a ha) (by omega) (by omega)⟩

theorem div {e1 e2 : Expr EF} {x y : C → ℕ} (h1 : PN m μ D env e1 x)
    (h2 : PN m μ D env e2 y) (hpos : ∀ a, D a → 0 < y a) :
    PN m μ D env (divX e1 e2) (fun a => x a / y a) := by
  refine ⟨by simp [divX, AllowedExpr, AllowedExprs, AllowedOp, h1.allowed, h2.allowed],
    h1.poly.mono (fun _ _ => Nat.div_le_self _ _), ?_⟩
  exact PB.op1 (divModPB h1 h2 hpos) (by simp [AllowedOp])
    (fun a _ => by simp [qrV, evalOp])

theorem mod {e1 e2 : Expr EF} {x y : C → ℕ} (h1 : PN m μ D env e1 x)
    (h2 : PN m μ D env e2 y) (hpos : ∀ a, D a → 0 < y a) :
    PN m μ D env (modX e1 e2) (fun a => x a % y a) := by
  refine ⟨by simp [modX, AllowedExpr, AllowedExprs, AllowedOp, h1.allowed, h2.allowed],
    h1.poly.mono (fun _ _ => Nat.mod_le _ _), ?_⟩
  have ht : PB (encProg m) μ D env (.op .tail [.call (some .divmod) [e1, e2]])
      (fun a => .list [.nat (x a % y a)]) :=
    PB.op1 (divModPB h1 h2 hpos) (by simp [AllowedOp])
      (fun a _ => by simp [qrV, evalOp])
  exact PB.op1 ht (by simp [AllowedOp]) (fun a _ => by simp [evalOp])

theorem succ {e : Expr EF} {x : C → ℕ} (h : PN m μ D env e x) :
    PN m μ D env (.op .succ [e]) (fun a => x a + 1) :=
  ⟨by simp [AllowedExpr, AllowedExprs, AllowedOp, h.allowed],
    h.poly.add (Poly.const 1),
    PB.op1 h.eval (by simp [AllowedOp]) (fun _ _ => by simp [evalOp])⟩

theorem pred {e : Expr EF} {x : C → ℕ} (h : PN m μ D env e x) :
    PN m μ D env (.op .pred [e]) (fun a => x a - 1) :=
  ⟨by simp [AllowedExpr, AllowedExprs, AllowedOp, h.allowed],
    h.poly.mono (fun _ _ => Nat.sub_le _ _),
    PB.op1 h.eval (by simp [AllowedOp]) (fun _ _ => by simp [evalOp])⟩

theorem isZero {e : Expr EF} {x : C → ℕ} (h : PN m μ D env e x) :
    PN m μ D env (.op .isZero [e]) (fun a => if x a = 0 then 1 else 0) :=
  ⟨by simp [AllowedExpr, AllowedExprs, AllowedOp, h.allowed],
    (Poly.const 1).mono (fun _ _ => by split <;> omega),
    PB.op1 h.eval (by simp [AllowedOp]) (fun _ _ => by simp [evalOp])⟩

theorem eq {e1 e2 : Expr EF} {x y : C → ℕ} (h1 : PN m μ D env e1 x)
    (h2 : PN m μ D env e2 y) :
    PN m μ D env (eqX e1 e2) (fun a => if x a = y a then 1 else 0) :=
  (isZero (add (sub h1 h2) (sub h2 h1))).congr fun a _ =>
    if_congr (by omega) rfl rfl

theorem lt {e1 e2 : Expr EF} {x y : C → ℕ} (h1 : PN m μ D env e1 x)
    (h2 : PN m μ D env e2 y) :
    PN m μ D env (ltX e1 e2) (fun a => if x a < y a then 1 else 0) :=
  (isZero (isZero (sub h2 h1))).congr fun a _ => by
    by_cases h : x a < y a
    · have : y a - x a ≠ 0 := by omega
      simp [h, this]
    · have : y a - x a = 0 := by omega
      simp [h, this]

/-- The length of a list. -/
def lengthX (xe : Expr EF) : Expr EF := .call (some .len) [xe]

theorem length {xe : Expr EF} {vs : C → List V} (ha : AllowedExpr xe)
    (hx : PB (encProg m) μ D env xe (fun a => .list (vs a))) :
    PN m μ D env (lengthX xe) (fun a => (vs a).length) := by
  have pv : Poly μ D (fun a => V.size (.list (vs a))) := hx.val_bound
  have pW : Poly μ D (fun a => valuesSize (vs a)) :=
    pv.mono fun a _ => by rw [sizeList]; omega
  have pl : Poly μ D (fun a => (vs a).length) :=
    pW.mono fun a _ => Runtime.valuesSize_ge_length _
  have pf : Poly μ D (fun a => frameSize [V.list (vs a)]) :=
    (pv.add (Poly.const 1)).mono fun a _ => by
      simp only [frameSize, List.length_cons, List.length_nil, sizeCons, sizeNil]
      omega
  refine ⟨by simp [lengthX, AllowedExpr, AllowedExprs, ha], pl, ?_⟩
  refine PB.call (PB.cons_list hx (PB.nil_list hx.env_bound)) (fun _ _ => rfl) ?_
  refine ⟨pf, fun a => 10 * ((vs a).length + 1),
    fun a => lengthSpace (vs a).length (valuesSize (vs a)),
    (Poly.const 10).mul (pl.add (Poly.const 1)),
    (((pl.mul (pW.add (Poly.const 20))).add ((Poly.const 4).mul pW)).add
      ((Poly.const 3).mul pl)).add (Poly.const 40),
    fun a _ => length_evalB (P := encProg m) (some .len) rfl rfl (vs a) _ le_rfl⟩

/-- Drop `k` elements from a list. -/
def dropX (ke xe : Expr EF) : Expr EF := .fold ke xe (.op .tail [.var 1])

theorem drop {ke xe : Expr EF} {k : C → ℕ} {vs : C → List V}
    (hk : PN m μ D env ke k) (ha : AllowedExpr xe)
    (hx : PB (encProg m) μ D env xe (fun a => .list (vs a))) :
    AllowedExpr (dropX ke xe) ∧
      PB (encProg m) μ D env (dropX ke xe) (fun a => .list ((vs a).drop (k a))) := by
  refine ⟨by simp [dropX, AllowedExpr, AllowedExprs, AllowedOp, hk.allowed, ha], ?_⟩
  have henv := hk.env_bound
  have pv : Poly μ D (fun a => V.size (.list (vs a))) := hx.val_bound
  have pacc : Poly (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < k q.1)
      (fun q => V.size (.list ((vs q.1).drop q.2))) :=
    (pv.comap (fun q : C × ℕ => q.1) fun _ h => h.1).mono fun q _ => by
      rw [sizeList, sizeList]
      have h := Runtime.valuesSize_append ((vs q.1).take q.2) ((vs q.1).drop q.2)
      rw [List.take_append_drop] at h
      omega
  have pi : Poly (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < k q.1)
      (fun q => q.2) :=
    (hk.poly.comap (fun q : C × ℕ => q.1) fun _ h => h.1).mono fun q hq => hq.2.le
  have fr : Poly (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < k q.1)
      (fun q => frameSize (.nat q.2 :: .list ((vs q.1).drop q.2) :: env q.1)) :=
    ((((henv.comap (fun q : C × ℕ => q.1) fun _ h => h.1).add pi.size).add pacc).add
      (Poly.const 3)).mono fun q _ => by
        rw [frameSize_cons2, sizeNat]
        omega
  have hstep : PB (encProg m) (fun q : C × ℕ => μ q.1)
      (fun q => D q.1 ∧ q.2 < k q.1)
      (fun q => .nat q.2 :: .list ((vs q.1).drop q.2) :: env q.1)
      (.op .tail [.var 1]) (fun q => .list ((vs q.1).drop (q.2 + 1))) := by
    have hv : PB (encProg m) (fun q : C × ℕ => μ q.1)
        (fun q => D q.1 ∧ q.2 < k q.1)
        (fun q => .nat q.2 :: .list ((vs q.1).drop q.2) :: env q.1)
        (.var 1) (fun q => .list ((vs q.1).drop q.2)) :=
      PB.var fr fun _ _ => rfl
    exact PB.op1 hv (by simp [AllowedOp])
      (fun q _ => by simp [evalOp, List.tail_drop])
  exact PB.fold (count := ke) (init := xe) k (fun a i => .list ((vs a).drop i))
    hk.poly hk.eval (hx.congr fun _ _ => by simp) hstep

def bitAtX (ke xe : Expr EF) : Expr EF := .op .head [dropX ke xe]

theorem bitAt {ke xe : Expr EF} {k : C → ℕ} {x : C → List Bool}
    (hk : PN m μ D env ke k) (ha : AllowedExpr xe)
    (hx : PB (encProg m) μ D env xe (fun a => .list (bitL (x a))))
    (b : C → Bool) (hb : ∀ a, D a → (x a)[k a]? = some (b a)) :
    PN m μ D env (bitAtX ke xe) (fun a => if b a then 1 else 0) := by
  obtain ⟨h1, h2⟩ := drop hk ha hx
  refine ⟨by simp [bitAtX, AllowedExpr, AllowedExprs, AllowedOp, h1],
    (Poly.const 1).mono (fun _ _ => by split <;> omega), ?_⟩
  refine PB.op1 h2 (by simp [AllowedOp]) fun a had => ?_
  have e : (bitL (x a))[k a]? = some (V.nat (if b a then 1 else 0)) := by
    simp [bitL, hb a had]
  simp [evalOp, List.head?_drop, e]

end PN

/-! ### Emitters -/

abbrev Emitter := Expr EF → Expr EF

/-- In every environment of the family, `E` prepends the bits `piece`. -/
def Emit (m : Expr EF) (μ : C → ℕ) (D : C → Prop) (env : C → List V)
    (E : Emitter) (piece : C → List Bool) : Prop :=
  Poly μ D (fun a => frameSize (env a)) →
    Poly μ D (fun a => (piece a).length) ∧
    ∀ (ae : Expr EF) (rest : C → List V), AllowedExpr ae →
      PB (encProg m) μ D env ae (fun a => .list (rest a)) →
      AllowedExpr (E ae) ∧
        PB (encProg m) μ D env (E ae)
          (fun a => .list (bitL (piece a) ++ rest a))

theorem bitL_append (x y : List Bool) : bitL (x ++ y) = bitL x ++ bitL y := by
  simp [bitL]

theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (B : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
      have hx := h x (by simp)
      have := ih fun y hy => h y (by simp [hy])
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        Nat.add_mul, one_mul]
      omega

/-- Sequential composition: the output of `E1` comes before that of `E2`. -/
def seqE (E1 E2 : Emitter) : Emitter := fun ae => E1 (E2 ae)

namespace Emit

theorem congr {E : Emitter} {p q : C → List Bool} (h : Emit m μ D env E p)
    (hq : ∀ a, D a → p a = q a) : Emit m μ D env E q := by
  intro henv
  obtain ⟨hl, he⟩ := h henv
  refine ⟨hl.mono fun a ha => by rw [hq a ha], fun ae rest ha hpb => ?_⟩
  obtain ⟨h1, h2⟩ := he ae rest ha hpb
  exact ⟨h1, h2.congr fun a had => by rw [hq a had]⟩

theorem nil : Emit m μ D env (fun ae => ae) (fun _ => []) := by
  intro _
  exact ⟨Poly.const 0, fun ae rest ha hpb => ⟨ha, hpb⟩⟩

theorem append {E1 E2 : Emitter} {p q : C → List Bool}
    (h1 : Emit m μ D env E1 p) (h2 : Emit m μ D env E2 q) :
    Emit m μ D env (seqE E1 E2) (fun a => p a ++ q a) := by
  intro henv
  obtain ⟨l1, e1⟩ := h1 henv
  obtain ⟨l2, e2⟩ := h2 henv
  refine ⟨(l1.add l2).mono fun a _ => by simp, fun ae rest ha hpb => ?_⟩
  obtain ⟨a2, b2⟩ := e2 ae rest ha hpb
  obtain ⟨a1, b1⟩ := e1 (E2 ae) (fun a => bitL (q a) ++ rest a) a2 b2
  exact ⟨a1, b1.congr fun a _ => by rw [bitL_append, List.append_assoc]⟩

/-- Prepend one bit given by a number expression. -/
theorem bit {be : Expr EF} {b : C → Bool}
    (hb : PN m μ D env be (fun a => if b a then 1 else 0)) :
    Emit m μ D env (fun ae => .op .cons [be, ae]) (fun a => [b a]) := by
  intro _
  refine ⟨Poly.const 1, fun ae rest ha hpb => ?_⟩
  refine ⟨by simp [AllowedExpr, AllowedExprs, AllowedOp, hb.allowed, ha], ?_⟩
  exact (PB.cons hb.eval hpb).congr fun a _ => by simp [bitL]

def bitsE : List Bool → Emitter
  | [] => fun ae => ae
  | b :: bs => fun ae => .op .cons [.lit (.nat (if b then 1 else 0)), bitsE bs ae]

theorem bits (bs : List Bool) : Emit m μ D env (bitsE bs) (fun _ => bs) := by
  induction bs with
  | nil => exact nil
  | cons b bs ih =>
      intro henv
      have h1 : Emit m μ D env
          (fun ae => .op .cons [.lit (.nat (if b then 1 else 0)), ae])
          (fun _ => [b]) :=
        bit (b := fun _ => b) (PN.lit (if b then 1 else 0) henv)
      exact append h1 ih henv

def natE (ne : Expr EF) : Emitter := fun ae => .call (some .wn) [ae, ne]

/-- Prepend the codec's encoding of a number. -/
theorem nat {ne : Expr EF} {n : C → ℕ} (hn : PN m μ D env ne n) :
    Emit m μ D env (natE ne) (fun a => BinaryCodec.writeNat (n a)) := by
  intro henv
  have pn := hn.poly
  have plen : Poly μ D (fun a => (BinaryCodec.writeNat (n a)).length) :=
    (((Poly.const 2).mul (pn.size.add (Poly.const 1))).add (Poly.const 1)).mono
      fun a _ => by
        rw [BinaryCodec.writeNat_length]
        have := width_le_size (n a)
        omega
  refine ⟨plen, fun ae rest ha hpb => ?_⟩
  refine ⟨by simp [natE, AllowedExpr, AllowedExprs, ha, hn.allowed], ?_⟩
  have pr : Poly μ D (fun a => V.size (.list (rest a))) := hpb.val_bound
  have pW : Poly μ D (fun a => valuesSize (rest a)) :=
    pr.mono fun a _ => by rw [sizeList]; omega
  have pargs : PBL (encProg m) μ D env [ae, ne]
      (fun a => [.list (rest a), .nat (n a)]) :=
    PB.cons_list hpb (PB.cons_list hn.eval (PB.nil_list henv))
  refine PB.call pargs (fun _ _ => rfl) ?_
  have pf : Poly μ D (fun a => frameSize [V.list (rest a), V.nat (n a)]) :=
    ((pr.add pn.size).add (Poly.const 3)).mono fun a _ => by
      simp only [frameSize, List.length_cons, List.length_nil, sizeCons, sizeNil,
        sizeNat]
      omega
  have ps := pn.size
  have pd : ∀ V' : C → ℕ, Poly μ D V' →
      Poly μ D (fun a => digitSpace (n a).size (V' a) (n a).size) := fun V' hV =>
    (((ps.mul ((((Poly.const 24).mul hV).add ((Poly.const 48).mul ps)).add
      (Poly.const 300))).add ((Poly.const 24).mul hV)).add
      ((Poly.const 60).mul ps)).add (Poly.const 400)
  refine ⟨pf, fun a => 200 * n a + 100 * ((n a).size + 1),
    fun a => writeSpace (frameSize [V.list (rest a), V.nat (n a)]) (n a).size
      (valuesSize (rest a)) (n a).size,
    ((Poly.const 200).mul pn).add ((Poly.const 100).mul (ps.add (Poly.const 1))),
    ((((pd _ ((pW.add ((Poly.const 2).mul ps)).add (Poly.const 3))).add
      (pd _ pW)).add ((Poly.const 4).mul pf)).add ((Poly.const 8).mul pW)).add
      ((Poly.const 20).mul ps) |>.add (Poly.const 100),
    fun a _ => ?_⟩
  exact writeNat_evalB (P := encProg m) (some .ones) (some .pay) rfl rfl rfl rfl
    (x := 1) (y := 0) rfl rfl (n a).size (valuesSize (rest a)) le_rfl le_rfl

def iteE (ce : Expr EF) (E1 E2 : Emitter) : Emitter :=
  fun ae => .ite ce (E1 ae) (E2 ae)

theorem ite {ce : Expr EF} {E1 E2 : Emitter} {f g : C → List Bool}
    (p : C → Prop) [DecidablePred p]
    (hc : PN m μ D env ce (fun a => if p a then 1 else 0))
    (h1 : Emit m μ (fun a => D a ∧ p a) env E1 f)
    (h2 : Emit m μ (fun a => D a ∧ ¬p a) env E2 g) :
    Emit m μ D env (iteE ce E1 E2) (fun a => if p a then f a else g a) := by
  intro henv
  obtain ⟨l1, e1⟩ := h1 (henv.restrict fun _ h => h.1)
  obtain ⟨l2, e2⟩ := h2 (henv.restrict fun _ h => h.1)
  refine ⟨(Poly.ite p l1 l2).mono fun a _ => by by_cases h : p a <;> simp [h],
    fun ae rest ha hpb => ?_⟩
  obtain ⟨a1, b1⟩ := e1 ae rest ha (hpb.restrict fun _ h => h.1)
  obtain ⟨a2, b2⟩ := e2 ae rest ha (hpb.restrict fun _ h => h.1)
  refine ⟨by simp [iteE, AllowedExpr, hc.allowed, a1, a2], ?_⟩
  exact (PB.ite p hc.eval b1 b2).congr fun a _ => by by_cases h : p a <;> simp [h]

def listE {α : Type} (l : List α) (E : α → Emitter) : Emitter :=
  fun ae => l.foldr (fun x e => E x e) ae

/-- Concatenation over a list fixed at compile time. -/
theorem list {α : Type} (l : List α) {E : α → Emitter} {f : α → C → List Bool}
    (h : ∀ x ∈ l, Emit m μ D env (E x) (f x)) :
    Emit m μ D env (listE l E) (fun a => l.flatMap fun x => f x a) := by
  induction l with
  | nil => exact nil
  | cons x l ih =>
      have := append (h x (by simp)) (ih fun y hy => h y (by simp [hy]))
      exact this

def loopE (c : ℕ) (body : Expr EF → Emitter) : Emitter :=
  fun ae => .fold (.var c) ae
    (body (PN.subX (.op .pred [.var (c + 2)]) (.var 0)) (.var 1))

/-- Concatenation of `f a 0, …, f a (N a - 1)`, where `N a` is `env a` at `c`.
The body sees the loop counter and the accumulator in front of the environment;
the expression it is given computes the index `j` of the piece. -/
theorem loop {c : ℕ} {body : Expr EF → Emitter} {N : C → ℕ}
    {f : C → ℕ → List Bool} (pN : Poly μ D N)
    (hc : ∀ a, D a → (env a)[c]? = some (.nat (N a)))
    (h : ∀ (acc : C × ℕ → V),
      Poly (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < N q.1)
        (fun q => V.size (acc q)) →
      ∀ je : Expr EF,
        PN m (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < N q.1)
          (fun q => .nat q.2 :: acc q :: env q.1) je
          (fun q => N q.1 - 1 - q.2) →
        Emit m (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < N q.1)
          (fun q => .nat q.2 :: acc q :: env q.1) (body je)
          (fun q => f q.1 (N q.1 - 1 - q.2))) :
    Emit m μ D env (loopE c body)
      (fun a => (List.range (N a)).flatMap (f a)) := by
  intro henv
  set D' : C × ℕ → Prop := fun q => D q.1 ∧ q.2 < N q.1 with hD'
  set μ' : C × ℕ → ℕ := fun q => μ q.1 with hμ'
  have henv1 : Poly μ' D' (fun q => frameSize (env q.1)) :=
    henv.comap (fun q : C × ℕ => q.1) fun _ h => h.1
  have pN1 : Poly μ' D' (fun q => N q.1) :=
    pN.comap (fun q : C × ℕ => q.1) fun _ h => h.1
  have pi : Poly μ' D' (fun q => q.2) := pN1.mono fun q hq => hq.2.le
  have fr : ∀ acc : C × ℕ → V, Poly μ' D' (fun q => V.size (acc q)) →
      Poly μ' D' (fun q => frameSize (.nat q.2 :: acc q :: env q.1)) := by
    intro acc pa
    exact (((henv1.add pi.size).add pa).add (Poly.const 3)).mono fun q _ => by
      rw [frameSize_cons2, sizeNat]
      omega
  have hje : ∀ acc : C × ℕ → V, Poly μ' D' (fun q => V.size (acc q)) →
      PN m μ' D' (fun q => .nat q.2 :: acc q :: env q.1)
        (PN.subX (.op .pred [.var (c + 2)]) (.var 0))
        (fun q => N q.1 - 1 - q.2) := by
    intro acc pa
    have hv : PN m μ' D' (fun q => .nat q.2 :: acc q :: env q.1) (.var (c + 2))
        (fun q => N q.1) :=
      PN.var (fr acc pa) pN1 fun q hq => by simpa using hc q.1 hq.1
    have hi : PN m μ' D' (fun q => .nat q.2 :: acc q :: env q.1) (.var 0)
        (fun q => q.2) := PN.var (fr acc pa) pi fun _ _ => rfl
    exact PN.sub (PN.pred hv) hi
  -- A uniform bound on the length of one piece.
  have p0 : Poly μ' D' (fun _ : C × ℕ => V.size (.list [])) := Poly.const _
  have hlen := (h (fun _ => .list []) p0 _ (hje _ p0) (fr _ p0)).1
  obtain ⟨c0, d0, hb⟩ := hlen
  set B : C → ℕ := fun a => c0 * (μ a + 1) ^ d0 with hB
  have pB : Poly μ D B := ⟨c0, d0, fun _ _ => le_rfl⟩
  have hpiece : ∀ a, D a → ∀ j, j < N a → (f a j).length ≤ B a := by
    intro a ha j hj
    have h1 := hb (a, N a - 1 - j) ⟨ha, by simp only; omega⟩
    have e : N a - 1 - (N a - 1 - j) = j := by omega
    simpa only [e] using h1
  have hpart : ∀ a, D a → ∀ i, i ≤ N a →
      ((List.range' (N a - i) i).flatMap (f a)).length ≤ N a * B a := by
    intro a ha i hi
    refine le_trans (length_flatMap_le _ _ (B a) fun j hj => ?_) ?_
    · rw [List.mem_range'_1] at hj
      exact hpiece a ha j (by omega)
    · rw [List.length_range']
      exact Nat.mul_le_mul_right _ hi
  have ptot : Poly μ D (fun a => ((List.range (N a)).flatMap (f a)).length) :=
    (pN.mul pB).mono fun a ha => by
      have := hpart a ha (N a) le_rfl
      simpa [List.range_eq_range'] using this
  refine ⟨ptot, fun ae rest ha hpb => ?_⟩
  set acc : C → ℕ → V := fun a i =>
    .list (bitL ((List.range' (N a - i) i).flatMap (f a)) ++ rest a) with hacc
  have pr : Poly μ D (fun a => V.size (.list (rest a))) := hpb.val_bound
  have pacc : Poly μ' D' (fun q => V.size (acc q.1 q.2)) := by
    have pr1 : Poly μ' D' (fun q => V.size (.list (rest q.1))) :=
      pr.comap (fun q : C × ℕ => q.1) fun _ h => h.1
    have pNB : Poly μ' D' (fun q => N q.1 * B q.1) :=
      (pN.mul pB).comap (fun q : C × ℕ => q.1) fun _ h => h.1
    refine (pr1.add ((Poly.const 2).mul pNB)).mono fun q hq => ?_
    have h1 := hpart q.1 hq.1 q.2 hq.2.le
    have h2 := bitL_size ((List.range' (N q.1 - q.2) q.2).flatMap (f q.1))
    simp only [hacc, sizeList, Runtime.valuesSize_append]
    omega
  have hbody := h (fun q => acc q.1 q.2) pacc _ (hje _ pacc)
  have hav : PB (encProg m) μ' D' (fun q => .nat q.2 :: acc q.1 q.2 :: env q.1)
      (.var 1) (fun q => .list
        (bitL ((List.range' (N q.1 - q.2) q.2).flatMap (f q.1)) ++ rest q.1)) :=
    PB.var (fr _ pacc) fun _ _ => rfl
  obtain ⟨ab, bb⟩ := (hbody (fr _ pacc)).2 (.var 1) _ trivial hav
  refine ⟨?_, ?_⟩
  · refine ⟨trivial, ha, ab⟩
  · have hcount : PB (encProg m) μ D env (.var c) (fun a => .nat (N a)) :=
      PB.var henv hc
    have hinit : PB (encProg m) μ D env ae (fun a => acc a 0) :=
      hpb.congr fun a _ => by simp [hacc, bitL]
    have hstep : PB (encProg m) μ' D'
        (fun q => .nat q.2 :: acc q.1 q.2 :: env q.1)
        (body (PN.subX (.op .pred [.var (c + 2)]) (.var 0)) (.var 1))
        (fun q => acc q.1 (q.2 + 1)) := by
      refine bb.congr fun q hq => ?_
      have e1 : N q.1 - (q.2 + 1) = N q.1 - 1 - q.2 := by
        have := hq.2
        omega
      have e2 : N q.1 - 1 - q.2 + 1 = N q.1 - q.2 := by
        have := hq.2
        omega
      simp only [hacc, e1]
      rw [List.range'_succ, e2, List.flatMap_cons, bitL_append, List.append_assoc]
    refine (PB.fold (count := .var c) (init := ae) N acc pN hcount hinit
      hstep).congr fun a _ => ?_
    simp [hacc, List.range_eq_range']

end Emit

end RegisterAutomata.PSpace.Lang
