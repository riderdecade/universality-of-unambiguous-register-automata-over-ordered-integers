import RegisterAutomata.PSpace.Membership.Compile

/-! Construction and evaluation of the compiled guard programs. -/

namespace RegisterAutomata.PSpace.Mem

open RegisterAutomata
open RegisterAutomata.PSpace
open RegisterAutomata.PSpace.Lang
open RegisterAutomata.PSpace.Lang.Lib
open RegisterAutomata.PSpace.Lang.Examples
open RegisterAutomata.IntegerBinary RegisterAutomata.WireAutomaton RegisterAutomata.CompactWire

variable {C : Type} {μ : C → ℕ} {D : C → Prop} {R : C → ℕ} {env : C → List V}

/-- Guard programs, as in the input encoding. -/
abbrev Prg := WireAutomaton.Program

/-! ### Appending -/

local instance : Inhabited V := ⟨.nat 0⟩

theorem size_append (x y : List V) :
    V.size (.list (x ++ y)) + 2 = V.size (.list x) + V.size (.list y) := by
  simp only [sizeList, Runtime.valuesSize_append]
  omega

theorem pAppendV {e1 e2 : E} {x y : C → List V}
    (h1 : MB μ D R env e1 (fun a => .list (x a)))
    (h2 : MB μ D R env e2 (fun a => .list (y a))) :
    MB μ D R env (appX e1 e2) (fun a => .list (x a ++ y a)) := by
  have p1 : Poly μ D (fun a => V.size (.list (x a))) := h1.vsize
  have p2 : Poly μ D (fun a => V.size (.list (y a))) := h2.vsize
  set D2 : C × List V → Prop := fun q => D q.1 ∧ q.2 <:+ x q.1 with hD2
  set arg : C × List V → List V := fun q => [.list q.2, .list (y q.1)] with harg
  set out : C × List V → V := fun q => .list (q.2 ++ y q.1) with hout
  have lift : ∀ f : C → ℕ, Poly μ D f →
      Poly (fun q : C × List V => μ q.1) D2 (fun q => f q.1) :=
    fun f h => h.comap (fun q : C × List V => q.1) fun _ h => h.1
  have ssize : ∀ a l, l <:+ x a → V.size (.list l) ≤ V.size (.list (x a)) := by
    intro a l ⟨p, e⟩
    have := SB.size_drop_le p.length (x a)
    rwa [← e, List.drop_left, e] at this
  have osize : ∀ a l, l <:+ x a →
      V.size (out (a, l)) ≤ V.size (.list (x a)) + V.size (.list (y a)) := by
    intro a l hl
    have h3 := size_append l (y a)
    have h4 := ssize a l hl
    simp only [hout]
    omega
  have hmain : MB μ D R env (appX e1 e2) (fun a => out (a, x a)) := by
    refine mrec (β := List V) .append arg out D2 (fun q => q.2.length) x (fun _ => rfl)
      (args2 h1 h2) (fun a ha => ⟨ha, List.suffix_refl _⟩) ?_ ?_ ?_ ?_
    · refine (lift _ p1).mono fun q hq => ?_
      have h3 := ssize _ _ hq.2
      have h4 := Runtime.valuesSize_ge_length q.2
      rw [sizeList] at h3
      omega
    · refine (((lift _ p1).add (lift _ p2)).add (Poly.const 2)).mono fun q hq => ?_
      have h3 := ssize _ _ hq.2
      simp only [harg, frameSize, List.length_cons, List.length_nil, sizeCons, sizeNil]
      omega
    · exact ((lift _ p1).add (lift _ p2)).mono fun q hq => osize _ _ hq.2
    · intro pf
      have v0 := vr (R := RR) pf 0 (w := fun q => .list q.1.2) fun _ => rfl
      have v1 := vr (R := RR) pf 1 (w := fun q => .list (y q.1.1)) fun _ => rfl
      refine (mite (misNil (xs := fun q : (C × List V) × ℕ => q.1.2) v0)
        (v1 := fun q => out q.1) (v2 := fun q => out q.1) ?_ ?_).congr
        fun q _ => ite_self _
      · exact (res v1 fun _ h => h.1).congr fun q hq => by simp [hout, hq.2]
      · set D' : (C × List V) × ℕ → Prop :=
          fun q => RD .append μ arg out D2 (fun q => q.2.length) q ∧ ¬q.1.2 = []
          with hD'
        have split : ∀ q, D' q → q.1.2 = q.1.2.headI :: q.1.2.tail := by
          intro q hq
          have := hq.2
          cases hl : q.1.2 with
          | nil => exact absurd hl this
          | cons z l => rfl
        have v0' := res v0 (D' := D') fun _ h => h.1
        have v1' := res v1 (D' := D') fun _ h => h.1
        have tsuf : ∀ q, D' q → q.1.2.tail <:+ x q.1.1 := fun q hq =>
          (List.tail_suffix _).trans hq.1.1.2
        have pres : Poly (Rμ μ) D' (fun q => V.size (out (q.1.1, q.1.2.tail))) := by
          have l : ∀ f : C → ℕ, Poly μ D f → Poly (Rμ μ) D' (fun q => f q.1.1) :=
            fun f h => h.comap (fun q : (C × List V) × ℕ => q.1.1) fun _ h => h.1.1.1
          exact ((l _ p1).add (l _ p2)).mono fun q hq => osize _ _ (tsuf q hq)
        have hcall := mself (C := C) (β := List V) (μ := μ) .append
          (es := [tailE (v 0), v 1]) (R' := RR)
          (arg := arg) (res := out) (D2 := D2) (depth := fun q => q.2.length)
          id (fun q => (q.1.1, q.1.2.tail))
          (args2 (mtail (xs := fun q : (C × List V) × ℕ => q.1.2) v0') v1')
          (fun _ => rfl) pres
          (fun q hq => ⟨hq.1.2, ⟨hq.1.1.1, tsuf q hq⟩, le_rfl, by
            have := hq.2
            have : q.1.2.length ≠ 0 := by simpa using this
            show q.1.2.tail.length < q.1.2.length
            simp only [List.length_tail]
            omega, rfl⟩)
        have hh : MB (Rμ μ) D' RR (Renv arg) (headE (v 0))
            (fun q => q.1.2.headI) :=
          mhead (xs := fun q : (C × List V) × ℕ => q.1.2.tail)
            (v0'.congr fun q hq => congrArg V.list (split q hq))
        refine (mcons (xs := fun q : (C × List V) × ℕ => q.1.2.tail ++ y q.1.1)
          hh hcall).congr fun q hq => ?_
        simp only [hout]
        conv_rhs => rw [split q hq]
        rfl
  exact hmain

theorem pAppend {α : Type} {enc : α → V} {e1 e2 : E} {x y : C → List α}
    (h1 : MB μ D R env e1 (fun a => .list ((x a).map enc)))
    (h2 : MB μ D R env e2 (fun a => .list ((y a).map enc))) :
    MB μ D R env (appX e1 e2) (fun a => .list ((x a ++ y a).map enc)) :=
  (pAppendV (x := fun a => (x a).map enc) (y := fun a => (y a).map enc) h1 h2).congr
    fun a _ => by rw [List.map_append]

/-! ### Constructors of guard programs -/

/-- Additive size of a guard program. -/
def psize (g : Prg) : ℕ := valuesSize (g.map encT)

theorem size_encG (g : Prg) : V.size (encG g) = 2 + psize g := sizeList _

theorem psize_append (g h : Prg) : psize (g ++ h) = psize g + psize h := by
  simp [psize, Runtime.valuesSize_append]

theorem psize_cons (i : PostfixGuard.Instruction) (g : Prg) :
    psize (i :: g) = V.size (encT i) + psize g := by
  simp [psize, sizeCons]

@[simp] theorem psize_nil : psize [] = 0 := rfl

theorem size_encT (i : PostfixGuard.Instruction) :
    V.size (encT i) = 5 + i.1.size + i.2.1.size + i.2.2.size := by
  simp only [encT, size_list3, sizeNat]
  omega

theorem mOne {e1 e2 e3 : E} {o s t : C → ℕ} (h1 : MN μ D R env e1 o)
    (h2 : MN μ D R env e2 s) (h3 : MN μ D R env e3 t) :
    MB μ D R env (oneE e1 e2 e3) (fun a => encG [(o a, s a, t a)]) :=
  mlist1 (mlist3 h1 h2 h3)

theorem mTruth (pf : Poly μ D (fun a => frameSize (env a))) :
    MB μ D R env truthE (fun _ => encG truthCode) :=
  mOne (mN 0 pf) (mN 0 pf) (mN 0 pf)

theorem mAppG {e1 e2 : E} {g h : C → Prg} (h1 : MB μ D R env e1 (fun a => encG (g a)))
    (h2 : MB μ D R env e2 (fun a => encG (h a))) :
    MB μ D R env (appX e1 e2) (fun a => encG (g a ++ h a)) :=
  pAppend (enc := encT) h1 h2

theorem mNeg {e : E} {g : C → Prg} (h : MB μ D R env e (fun a => encG (g a))) :
    MB μ D R env (negC e) (fun a => encG (negCode (g a))) :=
  mAppG h (mOne (mN 3 h.frame) (mN 0 h.frame) (mN 0 h.frame))

theorem mAnd {e1 e2 : E} {g h : C → Prg} (h1 : MB μ D R env e1 (fun a => encG (g a)))
    (h2 : MB μ D R env e2 (fun a => encG (h a))) :
    MB μ D R env (andC e1 e2) (fun a => encG (andCode (g a) (h a))) :=
  mAppG (mAppG h1 h2) (mOne (mN 4 h1.frame) (mN 0 h1.frame) (mN 0 h1.frame))

theorem mFalse (pf : Poly μ D (fun a => frameSize (env a))) :
    MB μ D R env falseE (fun _ => encG falseCode) := mNeg (mTruth pf)

/-! ### Leaf programs -/

theorem pEquality {e1 e2 e3 e4 e5 : E} {s t u x y : C → ℕ}
    (h1 : MN μ D R env e1 s) (h2 : MN μ D R env e2 t) (h3 : MN μ D R env e3 u)
    (h4 : MN μ D R env e4 x) (h5 : MN μ D R env e5 y) :
    MB μ D R env (c5 .equalityCode e1 e2 e3 e4 e5)
      (fun a => encG (equalityCode (s a, t a, u a, x a, y a))) := by
  refine call5 .equalityCode h1 h2 h3 h4 h5 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => .nat (s a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (t a)) fun _ => rfl
  have v2 := vr (R := R) pf 2 (w := fun a => .nat (u a)) fun _ => rfl
  have v3 := vr (R := R) pf 3 (w := fun a => .nat (x a)) fun _ => rfl
  have v4 := vr (R := R) pf 4 (w := fun a => .nat (y a)) fun _ => rfl
  have c := mor (meq v1 (mN 0 pf)) (res (meq v1 (msucc v0)) fun _ h => h.1)
  have inner := mite c
    (res (mOne (mN 1 pf) v3 v4) fun _ h => h.1)
    (res (mTruth pf) fun _ h => h.1)
  have c' : MP μ D R _ (orX (isZ (v 1)) (eqX (v 1) (succE (v 0))))
      (fun a => t a = 0 ∨ t a = s a + 1) :=
    mor (misZero v1) (res (meq v1 (msucc v0)) fun _ h => h.1)
  refine (mite (meq v1 v2)
    (res (mite c' (res (mOne (mN 1 pf) v3 v4) fun _ h => h.1)
      (res (mTruth pf) fun _ h => h.1)) fun _ h => h.1)
    (res (mFalse pf) fun _ h => h.1)).congr fun a _ => ?_
  simp only [equalityCode, eqCode, apply_ite encG]

theorem pLess {e1 e2 e3 e4 e5 : E} {s t u x y : C → ℕ}
    (h1 : MN μ D R env e1 s) (h2 : MN μ D R env e2 t) (h3 : MN μ D R env e3 u)
    (h4 : MN μ D R env e4 x) (h5 : MN μ D R env e5 y) :
    MB μ D R env (c5 .lessCode e1 e2 e3 e4 e5)
      (fun a => encG (lessCode (s a, t a, u a, x a, y a))) := by
  refine call5 .lessCode h1 h2 h3 h4 h5 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => .nat (s a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (t a)) fun _ => rfl
  have v2 := vr (R := R) pf 2 (w := fun a => .nat (u a)) fun _ => rfl
  have v3 := vr (R := R) pf 3 (w := fun a => .nat (x a)) fun _ => rfl
  have v4 := vr (R := R) pf 4 (w := fun a => .nat (y a)) fun _ => rfl
  have c' : MP μ D R _ (orX (isZ (v 1)) (eqX (v 1) (succE (v 0))))
      (fun a => t a = 0 ∨ t a = s a + 1) :=
    mor (misZero v1) (res (meq v1 (msucc v0)) fun _ h => h.1)
  refine (mite (meq v1 v2)
    (res (mite c' (res (mOne (mN 2 pf) v3 v4) fun _ h => h.1)
      (res (mFalse pf) fun _ h => h.1)) fun _ h => h.1)
    (res (mite (mlt v1 v2) (res (mTruth pf) fun _ h => h.1)
      (res (mFalse pf) fun _ h => h.1)) fun _ h => h.1)).congr fun a _ => ?_
  simp only [lessCode, ltCode, apply_ite encG]

theorem pCanonical {e1 e2 e3 : E} {s t x : C → ℕ} (h1 : MN μ D R env e1 s)
    (h2 : MN μ D R env e2 t) (h3 : MN μ D R env e3 x) :
    MB μ D R env (c3 .canonicalCode e1 e2 e3)
      (fun a => encG (CompactWire.canonicalCode (s a, t a, x a))) := by
  refine call3 .canonicalCode h1 h2 h3 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => .nat (s a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (t a)) fun _ => rfl
  have v2 := vr (R := R) pf 2 (w := fun a => .nat (x a)) fun _ => rfl
  refine (mite (misZero v1) (res (mOne (mN 2 pf) v2 (mN 1 pf)) fun _ h => h.1)
    (res (mite (meq v1 (msucc v0)) (res (mOne (mN 2 pf) (mN 1 pf) v2) fun _ h => h.1)
      (res (mOne (mN 1 pf) v2 (mN 1 pf)) fun _ h => h.1)) fun _ h => h.1)).congr
    fun a _ => ?_
  simp only [CompactWire.canonicalCode, ltCode, eqCode, apply_ite encG]

theorem psize_canonical (s t x : ℕ) :
    psize (CompactWire.canonicalCode (s, t, x)) ≤ 10 + x.size := by
  unfold CompactWire.canonicalCode ltCode eqCode
  have h1 : (1 : ℕ).size = 1 := Nat.size_one
  have h2 : (2 : ℕ).size = 2 := by decide
  split
  · simp only [psize_cons, psize_nil, size_encT, h1, h2]; omega
  · split <;> (simp only [psize_cons, psize_nil, size_encT, h1, h2]; omega)

theorem psize_eqCode (x y : ℕ) : psize (eqCode x y) = 6 + x.size + y.size := by
  simp only [eqCode, psize_cons, psize_nil, size_encT, Nat.size_one]
  omega

theorem psize_ltCode (x y : ℕ) : psize (ltCode x y) = 7 + x.size + y.size := by
  have h2 : (2 : ℕ).size = 2 := by decide
  simp only [ltCode, psize_cons, psize_nil, size_encT, h2]
  omega

theorem psize_truth : psize truthCode = 5 := by
  simp [truthCode, psize_cons, size_encT]

theorem psize_false : psize falseCode = 12 := by
  have h3 : (3 : ℕ).size = 2 := by decide
  simp [falseCode, negCode, truthCode, psize_cons, size_encT, h3]

theorem psize_and (g h : Prg) : psize (andCode g h) = psize g + psize h + 8 := by
  have h4 : (4 : ℕ).size = 3 := by decide
  simp [andCode, psize_append, psize_cons, size_encT, h4]
  omega

/-! ### Conjunctions over a range -/

theorem psize_allCodes (f : ℕ → Prg) (B : ℕ) (l : List ℕ)
    (h : ∀ j ∈ l, psize (f j) ≤ B) :
    psize (l.foldr (fun j acc => andCode (f j) acc) truthCode) ≤
      l.length * (B + 8) + 5 := by
  induction l with
  | nil => simp [psize_truth]
  | cons x l ih =>
      have h1 := h x (by simp)
      have h2 := ih fun j hj => h j (by simp [hj])
      simp only [List.foldr_cons, psize_and, List.length_cons, Nat.add_mul, one_mul]
      omega

theorem mAllCodes {ne be : E} {n : C → ℕ} {f : C → ℕ → Prg}
    (hn : MN μ D R env ne n) (hnp : Poly μ D n) {B : C → ℕ} (hB : Poly μ D B)
    (hf : ∀ a j, D a → j < n a → psize (f a j) ≤ B a)
    (hb : ∀ acc : C → ℕ → V,
      Poly (Lμ μ) (LD D n) (fun q => frameSize (Lenv env acc q)) →
      MB (Lμ μ) (LD D n) (LR R) (Lenv env acc) be
        (fun q => encG (f q.1 (n q.1 - q.2 - 1)))) :
    MB μ D R env (.fold ne truthE (andC be (v 1)))
      (fun a => encG (allCodes ((List.range (n a)).map (f a)))) := by
  have pacc : Poly (Lμ μ) (LD D n) (fun q => V.size (encG
      ((List.range' (n q.1 - q.2) q.2).foldr (fun j acc => andCode (f q.1 j) acc)
        truthCode))) := by
    refine ((Poly.const 7).add ((lp hnp n).mul
      ((lp hB n).add (Poly.const 8)))).mono fun q hq => ?_
    have h1 : q.2 < n q.1 := hq.2
    have := psize_allCodes (f q.1) (B q.1) (List.range' (n q.1 - q.2) q.2)
      fun j hj => by
        rw [List.mem_range'_1] at hj
        exact hf q.1 j hq.1 (by omega)
    rw [List.length_range'] at this
    rw [size_encG]
    have m : q.2 * (B q.1 + 8) ≤ n q.1 * (B q.1 + 8) := Nat.mul_le_mul_right _ h1.le
    show _ ≤ 7 + n q.1 * (B q.1 + 8)
    refine le_trans (Nat.add_le_add_left this 2) ?_
    omega
  refine (mfoldr (enc := encG) (h := fun a j acc => andCode (f a j) acc)
    (z := fun _ => truthCode) hn (mTruth hn.frame) pacc fun fr => ?_).congr
    fun a _ => by rw [allCodes, List.foldr_map]
  exact mAnd (hb _ fr) (la (R := R) fr)

theorem pPrefix {e : E} {k : C → ℕ} (h : MN μ D R env e k) (hk : Poly μ D k) :
    MB μ D R env (c1 .prefixCode e) (fun a => encG (CompactWire.prefixCode (k a))) := by
  refine call1 .prefixCode h rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => .nat (k a)) fun _ => rfl
  show MB μ D R _ prefixCodeBody _
  have hk1 : Poly μ D (fun a => k a + 1) := hk.add (Poly.const 1)
  refine mAllCodes (n := fun a => k a + 1)
    (f := fun a j => eqCode (k a + 2 + j) 0) (msucc v0) hk1
    (B := fun a => 2 * k a + 12) (((Poly.const 2).mul hk).add (Poly.const 12))
    (fun a j _ hj => by
      rw [psize_eqCode, Nat.size_zero]
      have : (k a + 2 + j).size ≤ k a + 2 + j := Nat.size_le.mpr Nat.lt_two_pow_self
      omega)
    (be := oneE (N 1) (addX (addX (v 2) (N 2)) (subX (v 2) (v 0))) (N 0))
    fun acc fr => ?_
  have c0 := lc (R := R) fr
  have k2 := lv (R := R) (acc := acc) (w := fun a => .nat (k a)) fr 0 fun _ => rfl
  refine (mOne (mN 1 fr) (madd (madd k2 (mN 2 fr)) (msub k2 c0)) (mN 0 fr)).congr
    fun q _ => ?_
  have e : k q.1 + 1 - q.2 - 1 = k q.1 - q.2 := by omega
  simp only [eqCode, e]

/-! ### Environments -/

def encEnv (p : CompactWire.Environment) : V :=
  .list [.list [.nat p.1.1, .nat p.1.2], .nat p.2.1, encNats p.2.2.1,
    encNats p.2.2.2.1, encNats p.2.2.2.2]

section EnvAccess

variable {e : E} {p : C → CompactWire.Environment}
  (h : MB μ D R env e (fun a => encEnv (p a)))
include h

theorem eHead : MB μ D R env (f0 e) (fun a => .list [.nat (p a).1.1, .nat (p a).1.2]) :=
  fld0 (x := fun a => .list [.nat (p a).1.1, .nat (p a).1.2])
    (xs := fun a => [.nat (p a).2.1, encNats (p a).2.2.1, encNats (p a).2.2.2.1,
      encNats (p a).2.2.2.2]) h

theorem eK : MN μ D R env (envK e) (fun a => (p a).1.1) :=
  fld0 (x := fun a => .nat (p a).1.1) (xs := fun a => [.nat (p a).1.2]) (eHead h)

theorem eS : MN μ D R env (envS e) (fun a => (p a).1.2) :=
  fld1 (x := fun a => .nat (p a).1.1) (y := fun a => .nat (p a).1.2)
    (xs := fun _ => []) (eHead h)

theorem eT : MN μ D R env (envT e) (fun a => (p a).2.1) :=
  fld1 (x := fun a => .list [.nat (p a).1.1, .nat (p a).1.2])
    (y := fun a => .nat (p a).2.1)
    (xs := fun a => [encNats (p a).2.2.1, encNats (p a).2.2.2.1,
      encNats (p a).2.2.2.2]) h

theorem eO : MB μ D R env (envO e) (fun a => encNats (p a).2.2.1) :=
  fld2 (x := fun a => .list [.nat (p a).1.1, .nat (p a).1.2])
    (y := fun a => .nat (p a).2.1) (z := fun a => encNats (p a).2.2.1)
    (xs := fun a => [encNats (p a).2.2.2.1, encNats (p a).2.2.2.2]) h

theorem eN : MB μ D R env (envN e) (fun a => encNats (p a).2.2.2.1) :=
  fld3 (x := fun a => .list [.nat (p a).1.1, .nat (p a).1.2])
    (y := fun a => .nat (p a).2.1) (z := fun a => encNats (p a).2.2.1)
    (u := fun a => encNats (p a).2.2.2.1)
    (xs := fun a => [encNats (p a).2.2.2.2]) h

theorem eA : MB μ D R env (envA e) (fun a => encNats (p a).2.2.2.2) :=
  fld4 (x := fun a => .list [.nat (p a).1.1, .nat (p a).1.2])
    (y := fun a => .nat (p a).2.1) (z := fun a => encNats (p a).2.2.1)
    (u := fun a => encNats (p a).2.2.2.1) (t := fun a => encNats (p a).2.2.2.2)
    (xs := fun _ => []) h

end EnvAccess

theorem mgetNat {xe ie : E} {l : C → List ℕ} {i : C → ℕ}
    (h : MB μ D R env xe (fun a => encNats (l a))) (hi : MN μ D R env ie i) :
    MN μ D R env (getDX xe ie (N 0)) (fun a => (l a)[i a]?.getD 0) :=
  mgetD (enc := fun n : ℕ => V.nat n) h hi (mN 0 h.frame)

/-- Register facts about old or new tags. -/
theorem pTagsCode {be : MF} {e : E} {p : C → CompactWire.Environment}
    {tags : CompactWire.Environment → List ℕ} {base : CompactWire.Environment → ℕ}
    {tagE slotE : E}
    (h : MB μ D R env e (fun a => encEnv (p a))) (hk : Poly μ D (fun a => (p a).1.1))
    (har : arity be = 1)
    (hbody : body be = letE (envK (v 0))
      (.fold (v 0) truthE
        (andC (c3 .canonicalCode (envS (v 3)) (getDX tagE (revX (v 2)) (N 0)) slotE)
          (v 1))))
    (hbase : ∀ q, base q ≤ q.1.1 + 3)
    (htag : ∀ (C' : Type) (μ' : C' → ℕ) (D' : C' → Prop) (R' : C' → ℕ)
      (env' : C' → List V) (q : C' → CompactWire.Environment),
      MB μ' D' R' env' (v 3) (fun a => encEnv (q a)) →
      MB μ' D' R' env' tagE (fun a => encNats (tags (q a))))
    (hslot : ∀ (C' : Type) (μ' : C' → ℕ) (D' : C' → Prop) (R' : C' → ℕ)
      (env' : C' → List V) (q : C' → CompactWire.Environment) (j : C' → ℕ),
      MN μ' D' R' env' (v 2) (fun a => (q a).1.1) →
      MN μ' D' R' env' (revX (v 2)) j →
      MN μ' D' R' env' slotE (fun a => base (q a) + j a)) :
    MB μ D R env (c1 be e) (fun a => encG (allCodes ((List.range (p a).1.1).map
      fun i => CompactWire.canonicalCode
        ((p a).1.2, (tags (p a))[i]?.getD 0, base (p a) + i)))) := by
  refine call1 be h har fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encEnv (p a)) fun _ => rfl
  rw [hbody]
  refine mlet (eK v0) fun pf1 => ?_
  have k0 := vr (R := R) pf1 0 (w := fun a => .nat (p a).1.1) fun _ => rfl
  refine mAllCodes (n := fun a => (p a).1.1)
    (f := fun a j => CompactWire.canonicalCode
      ((p a).1.2, (tags (p a))[j]?.getD 0, base (p a) + j)) k0 hk
    (B := fun a => 2 * (p a).1.1 + 13)
    (((Poly.const 2).mul hk).add (Poly.const 13))
    (fun a j _ hj => by
      refine le_trans (psize_canonical _ _ _) ?_
      have h1 := hbase (p a)
      have : (base (p a) + j).size ≤ base (p a) + j :=
        Nat.size_le.mpr Nat.lt_two_pow_self
      omega)
    (be := c3 .canonicalCode (envS (v 3)) (getDX tagE (revX (v 2)) (N 0)) slotE)
    fun acc fr => ?_
  have k2 := lv (R := R) (acc := acc) (w := fun a => .nat (p a).1.1) fr 0 fun _ => rfl
  have p3 := lv (R := R) (acc := acc) (w := fun a => encEnv (p a)) fr 1 fun _ => rfl
  have idx := mrev fr k2
  exact pCanonical (eS p3)
    (mgetNat (htag _ _ _ _ _ (fun q : C × ℕ => p q.1) p3) idx)
    (hslot _ _ _ _ _ (fun q : C × ℕ => p q.1) _ k2 idx)

theorem pOld {e : E} {p : C → CompactWire.Environment}
    (h : MB μ D R env e (fun a => encEnv (p a))) (hk : Poly μ D (fun a => (p a).1.1)) :
    MB μ D R env (c1 .oldCode e) (fun a => encG (oldCode (p a))) :=
  pTagsCode (be := .oldCode) (tags := fun q => q.2.2.1) (base := fun _ => 2)
    (tagE := envO (v 3)) (slotE := addX (N 2) (revX (v 2))) h hk rfl rfl
    (fun _ => by omega)
    (fun _ _ _ _ _ _ h => eO h)
    (fun _ _ _ _ _ _ _ _ hj => madd (mN 2 hj.frame) hj)

theorem pNew {e : E} {p : C → CompactWire.Environment}
    (h : MB μ D R env e (fun a => encEnv (p a))) (hk : Poly μ D (fun a => (p a).1.1)) :
    MB μ D R env (c1 .newCode e) (fun a => encG (newCode (p a))) :=
  pTagsCode (be := .newCode) (tags := fun q => q.2.2.2.1)
    (base := fun q => q.1.1 + 3) (tagE := envN (v 3))
    (slotE := addX (addX (v 2) (N 3)) (revX (v 2))) h hk rfl rfl
    (fun _ => le_rfl)
    (fun _ _ _ _ _ _ h => eN h)
    (fun _ _ _ _ _ _ _ hk hj => madd (madd hk (mN 3 hk.frame)) hj)

/-! ### Translating a source guard -/

theorem pPayload {e1 e2 : E} {k i : C → ℕ} (h1 : MN μ D R env e1 k)
    (h2 : MN μ D R env e2 i) :
    MN μ D R env (c2 .payloadSlot e1 e2) (fun a => payloadSlot (k a) (i a)) := by
  refine call2 .payloadSlot h1 h2 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => .nat (k a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (i a)) fun _ => rfl
  refine (mite (misZero v1) (res (mN 0 pf) fun _ h => h.1)
    (res (mite (mle v1 v0) (res (msucc v1) fun _ h => h.1)
      (res (mite (mle v1 (madd v0 v0)) (res (msucc (msucc v1)) fun _ h => h.1)
        (res (mN 1 pf) fun _ h => h.1)) fun _ h => h.1)) fun _ h => h.1)).congr
    fun a _ => ?_
  have e : k a + k a = 2 * k a := by omega
  simp only [payloadSlot, e, apply_ite V.nat, Nat.add_assoc]

theorem pSlotTag {e1 e2 : E} {p : C → CompactWire.Environment} {i : C → ℕ}
    (h1 : MB μ D R env e1 (fun a => encEnv (p a))) (h2 : MN μ D R env e2 i) :
    MN μ D R env (c2 .slotTag e1 e2) (fun a => slotTag (p a) (i a)) := by
  refine call2 .slotTag h1 h2 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encEnv (p a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (i a)) fun _ => rfl
  have k := eK v0
  have A := mgetNat (eO v0) (mpred v1)
  have B := mgetNat (eN v0) (msub v1 (msucc k))
  have Z := msucc (mgetNat (eA v0) (msub v1 (msucc (madd k k))))
  refine (mite (misZero v1) (res (eT v0) fun _ h => h.1)
    (res (mite (mle v1 k) (res A fun _ h => h.1)
      (res (mite (mle v1 (madd k k)) (res B fun _ h => h.1)
        (res Z fun _ h => h.1)) fun _ h => h.1)) fun _ h => h.1)).congr
    fun a _ => ?_
  have e : (p a).1.1 + (p a).1.1 = 2 * (p a).1.1 := by omega
  have e1 : (p a).1.1 + 1 = 1 + (p a).1.1 := by omega
  have e2 : 2 * (p a).1.1 + 1 = 1 + 2 * (p a).1.1 := by omega
  simp only [slotTag, e, e1, e2, apply_ite V.nat]

theorem pInstruction {e1 e2 : E} {p : C → CompactWire.Environment}
    {o : C → PostfixGuard.Instruction}
    (h1 : MB μ D R env e1 (fun a => encEnv (p a)))
    (h2 : MB μ D R env e2 (fun a => encT (o a))) :
    MB μ D R env (c2 .instructionCode e1 e2)
      (fun a => encG (instructionCode (p a) (o a))) := by
  refine call2 .instructionCode h1 h2 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encEnv (p a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => encT (o a)) fun _ => rfl
  have o0 : MN μ D R _ (f0 (v 1)) (fun a => (o a).1) :=
    fld0 (x := fun a => .nat (o a).1)
      (xs := fun a => [.nat (o a).2.1, .nat (o a).2.2]) v1
  have o1 : MN μ D R _ (f1 (v 1)) (fun a => (o a).2.1) :=
    fld1 (x := fun a => .nat (o a).1) (y := fun a => .nat (o a).2.1)
      (xs := fun a => [.nat (o a).2.2]) v1
  have o2 : MN μ D R _ (f2 (v 1)) (fun a => (o a).2.2) :=
    fld2 (x := fun a => .nat (o a).1) (y := fun a => .nat (o a).2.1)
      (z := fun a => .nat (o a).2.2) (xs := fun _ => []) v1
  have t1 := pSlotTag v0 o1
  have t2 := pSlotTag v0 o2
  have s1 := pPayload (eK v0) o1
  have s2 := pPayload (eK v0) o2
  have A := pEquality (eS v0) t1 t2 s1 s2
  have B := pLess (eS v0) t1 t2 s1 s2
  refine (mite (meq o0 (mN 1 pf)) (res A fun _ h => h.1)
    (res (mite (meq o0 (mN 2 pf)) (res B fun _ h => h.1)
      (res (mlist1 v1) fun _ h => h.1)) fun _ h => h.1)).congr fun a _ => ?_
  have e : V.list [encT (o a)] = encG [o a] := rfl
  simp only [instructionCode, e, apply_ite encG]

theorem psize_equality (s t u x y : ℕ) :
    psize (equalityCode (s, t, u, x, y)) ≤ 12 + x.size + y.size := by
  unfold equalityCode
  dsimp only
  split
  · split
    · rw [psize_eqCode]; omega
    · rw [psize_truth]; omega
  · rw [psize_false]; omega

theorem psize_less (s t u x y : ℕ) :
    psize (lessCode (s, t, u, x, y)) ≤ 12 + x.size + y.size := by
  unfold lessCode
  dsimp only
  split
  · split
    · rw [psize_ltCode]; omega
    · rw [psize_false]; omega
  · split
    · rw [psize_truth]; omega
    · rw [psize_false]; omega

theorem payloadSlot_le (k i : ℕ) : payloadSlot k i ≤ 2 * k + 2 := by
  unfold payloadSlot
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem psize_instruction (p : CompactWire.Environment) (o : PostfixGuard.Instruction) :
    psize (instructionCode p o) ≤ 4 * p.1.1 + 16 + V.size (encT o) := by
  have h : ∀ i, (payloadSlot p.1.1 i).size ≤ 2 * p.1.1 + 2 := fun i =>
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (payloadSlot_le _ _)
  have h1 := h o.2.1
  have h2 := h o.2.2
  unfold instructionCode
  dsimp only
  split
  · exact (psize_equality _ _ _ _ _).trans (by omega)
  · split
    · exact (psize_less _ _ _ _ _).trans (by omega)
    · rw [psize_cons, psize_nil]; omega

theorem psize_mem {o : PostfixGuard.Instruction} {g : Prg} (h : o ∈ g) :
    V.size (encT o) ≤ V.size (encG g) :=
  SB.size_mem_le (List.mem_map_of_mem h)

theorem psize_flat (f : ℕ → Prg) (B : ℕ) (l : List ℕ) (h : ∀ j ∈ l, psize (f j) ≤ B) :
    psize (l.foldr (fun j acc => f j ++ acc) []) ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
      have h1 := h x (by simp)
      have h2 := ih fun j hj => h j (by simp [hj])
      simp only [List.foldr_cons, psize_append, List.length_cons, Nat.add_mul, one_mul]
      omega

theorem pTranslated {e1 e2 : E} {p : C → CompactWire.Environment} {g : C → Prg}
    (h1 : MB μ D R env e1 (fun a => encEnv (p a)))
    (h2 : MB μ D R env e2 (fun a => encG (g a)))
    (hk : Poly μ D (fun a => (p a).1.1)) :
    MB μ D R env (c2 .translated e1 e2)
      (fun a => encG (translatedCode (p a) (g a))) := by
  refine call2 .translated h1 h2 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encEnv (p a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .list ((g a).map encT)) fun _ => rfl
  have pg : Poly μ D (fun a => V.size (encG (g a))) := v1.vsize
  have pl : Poly μ D (fun a => (g a).length) :=
    pg.mono fun a _ => length_le_size encT _
  show MB μ D R _ translatedBody _
  refine mlet (mlenMap (enc := encT) v1) fun pf1 => ?_
  have n0 := vr (R := R) pf1 0 (w := fun a => .nat (g a).length) fun _ => rfl
  set d : PostfixGuard.Instruction := (0, 0, 0) with hd
  set f : C → ℕ → Prg := fun a j => instructionCode (p a) ((g a)[j]?.getD d) with hf
  set B : C → ℕ := fun a => 4 * (p a).1.1 + 16 + V.size (encG (g a)) with hBdef
  have pB : Poly μ D B := (((Poly.const 4).mul hk).add (Poly.const 16)).add pg
  have fb : ∀ a j, j < (g a).length → psize (f a j) ≤ B a := by
    intro a j hj
    simp only [hf, hBdef, List.getElem?_eq_getElem hj, Option.getD_some]
    exact (psize_instruction _ _).trans
      (Nat.add_le_add_left (psize_mem (List.getElem_mem hj)) _)
  have key : ∀ a, (List.range (g a).length).foldr (fun j acc => f a j ++ acc) [] =
      translatedCode (p a) (g a) := by
    intro a
    rw [hf]
    dsimp only
    rw [foldr_range_getD (g a) d (fun o acc => instructionCode (p a) o ++ acc) []]
    unfold translatedCode
    induction g a with
    | nil => rfl
    | cons o l ih => simp [ih]
  have pacc : Poly (Lμ μ) (LD D (fun a => (g a).length)) (fun q => V.size (encG
      ((List.range' ((g q.1).length - q.2) q.2).foldr
        (fun j acc => f q.1 j ++ acc) []))) := by
    refine ((Poly.const 2).add ((lp pl _).mul (lp pB _))).mono fun q hq => ?_
    have h1 : q.2 < (g q.1).length := hq.2
    have := psize_flat (f q.1) (B q.1)
      (List.range' ((g q.1).length - q.2) q.2) fun j hj => by
        rw [List.mem_range'_1] at hj
        exact fb q.1 j (by omega)
    rw [List.length_range'] at this
    rw [size_encG]
    exact Nat.add_le_add_left (this.trans (Nat.mul_le_mul_right _ h1.le)) 2
  refine (mfoldr (enc := encG) (h := fun a j acc => f a j ++ acc) (z := fun _ => [])
    n0 (mnil pf1) pacc fun fr => ?_).congr fun a _ => by rw [key]
  set acc : C → ℕ → V := fun a i => encG ((List.range' ((g a).length - i) i).foldr
    (fun j acc => f a j ++ acc) [])
  have n2 := lv (R := R) (acc := acc) (w := fun a => .nat (g a).length) fr 0
    fun _ => rfl
  have p3 := lv (R := R) (acc := acc) (w := fun a => encEnv (p a)) fr 1 fun _ => rfl
  have g4 := lv (R := R) (acc := acc) (w := fun a => .list ((g a).map encT)) fr 2
    fun _ => rfl
  have el := mnth (enc := encT) (xs := fun q : C × ℕ => g q.1)
    (w := fun q => (g q.1)[(g q.1).length - q.2 - 1]?.getD d) g4 (mrev fr n2)
    (fun q hq => by
      have h1 : q.2 < (g q.1).length := hq.2
      have h2 : (g q.1).length - q.2 - 1 < (g q.1).length := by omega
      simp [h2])
  exact mAppG (pInstruction p3 el) (la (R := R) fr)

theorem pSimulation {e1 e2 : E} {p : C → CompactWire.Environment} {g : C → Prg}
    (h1 : MB μ D R env e1 (fun a => encEnv (p a)))
    (h2 : MB μ D R env e2 (fun a => encG (g a)))
    (hk : Poly μ D (fun a => (p a).1.1)) :
    MB μ D R env (c2 .simulationCode e1 e2)
      (fun a => encG (CompactWire.simulationCode (p a) (g a))) := by
  refine call2 .simulationCode h1 h2 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encEnv (p a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => encG (g a)) fun _ => rfl
  exact mAnd (mOne (mN 1 pf) (madd (eK v0) (mN 2 pf)) (mN 1 pf))
    (mAnd (pCanonical (eS v0) (eT v0) (mN 0 pf))
      (mAnd (pOld v0 hk) (mAnd (pNew v0 hk) (pTranslated v0 v1 hk))))

/-! ### The compiled guards -/

theorem pLetterSym {es ex : E} {s x : C → ℕ} (h1 : MN μ D R env es s)
    (h2 : MN μ D R env ex x) :
    MN μ D R env (letterSymX es ex) (fun a => letterSymbol (s a) (x a)) :=
  mdiv (mpred h2) (madd h1 (mN 2 h1.frame)) fun _ _ => by omega

theorem pLetterTag {es ex : E} {s x : C → ℕ} (h1 : MN μ D R env es s)
    (h2 : MN μ D R env ex x) :
    MN μ D R env (letterTagX es ex) (fun a => letterTag (s a) (x a)) :=
  mmod (mpred h2) (madd h1 (mN 2 h1.frame)) fun _ _ => by omega

theorem pGetGuard {t a b c : E} {tb : C → Table} {i j k : C → ℕ}
    (h : MB μ D R env t (fun x => encTable (tb x))) (h1 : MN μ D R env a i)
    (h2 : MN μ D R env b j) (h3 : MN μ D R env c k) :
    MB μ D R env (getGuardX t a b c)
      (fun x => encG (getGuard (tb x) (i x) (j x) (k x))) := by
  have s1 := mgetD (enc := encSRow) (d := fun _ => []) h h1 (mnil h.frame)
  have s2 := mgetD (enc := encRow) (d := fun _ => []) s1 h2 (mnil h.frame)
  exact mgetD (enc := encG) (d := fun _ => []) s2 h3 (mnil h.frame)

theorem pGuardEntry {e1 e2 e3 e4 : E} {w : C → CompileArgs} {s x t : C → ℕ}
    (h1 : MB μ D R env e1 (fun a => encW (w a))) (h2 : MN μ D R env e2 s)
    (h3 : MN μ D R env e3 x) (h4 : MN μ D R env e4 t)
    (hk : Poly μ D (fun a => (w a).2.2.1.2.1)) :
    MB μ D R env (c4 .guardEntry e1 e2 e3 e4)
      (fun a => encG (CompactWire.guardEntry (w a, s a, x a, t a))) := by
  refine call4 .guardEntry h1 h2 h3 h4 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encW (w a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (s a)) fun _ => rfl
  have v2 := vr (R := R) pf 2 (w := fun a => .nat (x a)) fun _ => rfl
  have v3 := vr (R := R) pf 3 (w := fun a => .nat (t a)) fun _ => rfl
  have kk := aK v0
  have ss := aS v0
  have sc1 := pStateControl kk ss v1 hk
  have sc3 := pStateControl kk ss v3 hk
  have c1' := mand (misZero v2) (res (mand (mnz v3) (res (mand (meq sc3 (aI v0))
    (res (pTagsZero kk ss v3 (aZ v0) hk) fun _ h => h.1)) fun _ h => h.1))
    fun _ h => h.1)
  have yes1 := pPrefix kk hk
  have c2' := mand (mnz v2) (res (mnz v3) fun _ h => h.1)
  have en : MB μ D R _ (list5 (list2 (machK (v 0)) (specS (v 0)))
      (letterTagX (specS (v 0)) (v 2))
      (c3 .stateTags (machK (v 0)) (specS (v 0)) (v 1))
      (c3 .stateTags (machK (v 0)) (specS (v 0)) (v 3)) (specA (v 0)))
      (fun a => encEnv (entryEnvironment (w a, s a, x a, t a))) :=
    mlist5 (mlist2 kk ss) (pLetterTag ss v2) (pStateTags kk ss v1 hk)
      (pStateTags kk ss v3 hk) (aAnchors v0)
  have gg := pGetGuard (aTable v0) sc1 (pLetterSym ss v2) sc3
  have yes2 := pSimulation en gg hk
  refine (mite (misZero v1)
    (res (mite c1' (res yes1 fun _ h => h.1) (res (mFalse pf) fun _ h => h.1))
      fun _ h => h.1)
    (res (mite c2' (res yes2 fun _ h => h.1) (res (mFalse pf) fun _ h => h.1))
      fun _ h => h.1)).congr fun a _ => ?_
  simp only [CompactWire.guardEntry, apply_ite encG]

theorem pCheckerGuard {e1 e2 e3 e4 : E} {sp : C → WireSpec} {s x t : C → ℕ}
    (h1 : MB μ D R env e1 (fun a => encSpec (sp a))) (h2 : MN μ D R env e2 s)
    (h3 : MN μ D R env e3 x) (h4 : MN μ D R env e4 t) :
    MB μ D R env (c4 .checkerGuard e1 e2 e3 e4)
      (fun a => encG (checkerGuard (sp a, s a, x a, t a))) := by
  refine call4 .checkerGuard h1 h2 h3 h4 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encSpec (sp a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (s a)) fun _ => rfl
  have v2 := vr (R := R) pf 2 (w := fun a => .nat (x a)) fun _ => rfl
  have v3 := vr (R := R) pf 3 (w := fun a => .nat (t a)) fun _ => rfl
  have s0 : MN μ D R _ (f0 (v 0)) (fun a => (sp a).1) :=
    fld0 (x := fun a => .nat (sp a).1)
      (xs := fun a => [.nat (sp a).2.1, encNats (sp a).2.2]) v0
  have an : MB μ D R _ (f2 (v 0)) (fun a => encNats (sp a).2.2) :=
    fld2 (x := fun a => .nat (sp a).1) (y := fun a => .nat (sp a).2.1)
      (z := fun a => encNats (sp a).2.2) (xs := fun _ => []) v0
  have p0 : Poly μ D (fun _ => 0) := Poly.const 0
  have c1' := mand (misZero v2) (res (meq v3 (mN 1 pf)) fun _ h => h.1)
  have yes1 := pPrefix (mN (R := R) 0 pf) p0
  have c2' := mand (mnz v2) (res (meq v3 (mN 1 pf)) fun _ h => h.1)
  have en : MB μ D R _ (list5 (list2 (N 0) (f0 (v 0))) (letterTagX (f0 (v 0)) (v 2))
      nilE nilE (f2 (v 0)))
      (fun a => encEnv ((0, (sp a).1), letterTag (sp a).1 (x a), [], [], (sp a).2.2)) :=
    mlist5 (mlist2 (mN 0 pf) s0) (pLetterTag s0 v2) (mnil pf) (mnil pf) an
  have yes2 := pSimulation en (mTruth pf) p0
  refine (mite (misZero v1)
    (res (mite c1' (res yes1 fun _ h => h.1) (res (mFalse pf) fun _ h => h.1))
      fun _ h => h.1)
    (res (mite c2' (res yes2 fun _ h => h.1) (res (mFalse pf) fun _ h => h.1))
      fun _ h => h.1)).congr fun a _ => ?_
  simp only [checkerGuard, apply_ite encG]

/-! ### Evaluating a guard program -/

theorem mHeadD {e : E} {s : C → List Bool}
    (h : MB μ D R env e (fun a => encBools (s a))) :
    MP μ D R env (headDX e) (fun a => (s a).head?.getD false = true) := by
  have h' : MB μ D R env e (fun a => .list ((s a).map encB)) := h
  have c := misNil (xs := fun a => (s a).map encB) h'
  have hn : MB μ (fun a => D a ∧ ¬(s a).map encB = []) R env (headE e)
      (fun a => encB ((s a).head?.getD false)) := by
    refine mhead (x := fun a => encB ((s a).head?.getD false))
      (xs := fun a => ((s a).tail).map encB) ((res h' fun _ h => h.1).congr
      fun a ha => ?_)
    have := ha.2
    cases hs : s a with
    | nil => simp [hs] at this
    | cons b l => simp
  refine (mite c (res (mN 0 h.frame) fun _ h => h.1) hn).congr fun a _ => ?_
  cases hs : s a with
  | nil => simp [hs]
  | cons b l => cases b <;> simp [hs, encB, bnat]

theorem mTailB {e : E} {s : C → List Bool}
    (h : MB μ D R env e (fun a => encBools (s a))) :
    MB μ D R env (tailE e) (fun a => encBools (s a).tail) :=
  (mtail (xs := fun a => (s a).map encB) h).congr fun a _ => by
    rw [encBools, List.map_tail]

theorem mConsB {e l : E} {p : C → Prop} [DecidablePred p] {s : C → List Bool}
    {b : C → Bool} (h : MP μ D R env e p)
    (hl : MB μ D R env l (fun a => encBools (s a)))
    (hb : ∀ a, D a → (b a = true ↔ p a)) :
    MB μ D R env (consE e l) (fun a => encBools (b a :: s a)) :=
  (mcons (xs := fun a => (s a).map encB) h hl).congr fun a ha => by
    have : encB (b a) = .nat (if p a then 1 else 0) := by
      by_cases hp : p a
      · simp [encB, bnat, (hb a ha).mpr hp, hp]
      · have : b a = false := by
          cases h : b a
          · rfl
          · exact absurd ((hb a ha).mp h) hp
        simp [encB, bnat, this, hp]
    simp only [encBools, List.map_cons, this]

theorem pStep {e1 e2 e3 : E} {vals : C → List ℕ} {s : C → List Bool}
    {o : C → PostfixGuard.Instruction}
    (h1 : MB μ D R env e1 (fun a => encNats (vals a)))
    (h2 : MB μ D R env e2 (fun a => encBools (s a)))
    (h3 : MB μ D R env e3 (fun a => encT (o a))) :
    MB μ D R env (c3 .step e1 e2 e3)
      (fun a => encBools (PostfixGuard.step (vals a) (s a) (o a))) := by
  refine call3 .step h1 h2 h3 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encNats (vals a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => encBools (s a)) fun _ => rfl
  have v2 := vr (R := R) pf 2 (w := fun a => encT (o a)) fun _ => rfl
  have o0 : MN μ D R _ (f0 (v 2)) (fun a => (o a).1) :=
    fld0 (x := fun a => .nat (o a).1)
      (xs := fun a => [.nat (o a).2.1, .nat (o a).2.2]) v2
  have o1 : MN μ D R _ (f1 (v 2)) (fun a => (o a).2.1) :=
    fld1 (x := fun a => .nat (o a).1) (y := fun a => .nat (o a).2.1)
      (xs := fun a => [.nat (o a).2.2]) v2
  have o2 : MN μ D R _ (f2 (v 2)) (fun a => (o a).2.2) :=
    fld2 (x := fun a => .nat (o a).1) (y := fun a => .nat (o a).2.1)
      (z := fun a => .nat (o a).2.2) (xs := fun _ => []) v2
  have l1 := mgetNat v0 o1
  have l2 := mgetNat v0 o2
  have b0 := mConsB (b := fun _ => true) (p := fun _ => True)
    ((mN (R := R) 1 pf).congr fun _ _ => by simp) v1 (fun _ _ => by simp)
  have b1 := mConsB
    (b := fun a => decide (PostfixGuard.lookup (vals a) (o a).2.1 =
      PostfixGuard.lookup (vals a) (o a).2.2))
    (meq l1 l2) v1 (fun _ _ => by simp [PostfixGuard.lookup])
  have b2 := mConsB
    (b := fun a => PostfixGuard.less (PostfixGuard.lookup (vals a) (o a).2.1)
      (PostfixGuard.lookup (vals a) (o a).2.2))
    (mand (mnz l1) (res (mand (mnz l2) (res (mlt l1 l2) fun _ h => h.1))
      fun _ h => h.1)) v1 (fun a _ => by
        simp only [PostfixGuard.less, PostfixGuard.lookup, decide_eq_true_eq]
        omega)
  have hd := mHeadD v1
  have b3 := mConsB (b := fun a => !(s a).head?.getD false)
    (p := fun a => (if (s a).head?.getD false = true then 1 else 0) = 0)
    (misZero hd) (mTailB v1) (fun a _ => by
      cases (s a).head?.getD false <;> simp)
  have b4 := mConsB
    (b := fun a => (s a).tail.head?.getD false && (s a).head?.getD false)
    (mand (mHeadD (mTailB v1)) (res hd fun _ h => h.1)) (mTailB (mTailB v1))
    (fun a _ => by rw [Bool.and_eq_true])
  have b5 := mConsB (b := fun _ => false) (p := fun _ => False)
    ((mN (R := R) 0 pf).congr fun _ _ => by simp) v1 (fun _ _ => by simp)
  refine (mite (misZero o0) (res b0 fun _ h => h.1)
    (res (mite (meq o0 (mN 1 pf)) (res b1 fun _ h => h.1)
      (res (mite (meq o0 (mN 2 pf)) (res b2 fun _ h => h.1)
        (res (mite (meq o0 (mN 3 pf)) (res b3 fun _ h => h.1)
          (res (mite (meq o0 (mN 4 pf)) (res b4 fun _ h => h.1)
            (res b5 fun _ h => h.1)) fun _ h => h.1)) fun _ h => h.1))
        fun _ h => h.1)) fun _ h => h.1)).congr fun a _ => ?_
  simp only [PostfixGuard.step, apply_ite encBools]

theorem step_length (vals : List ℕ) (s : List Bool) (o : PostfixGuard.Instruction) :
    (PostfixGuard.step vals s o).length ≤ s.length + 1 := by
  unfold PostfixGuard.step
  repeat' split
  all_goals simp only [List.length_cons, List.length_tail]
  all_goals omega

theorem run_length (vals : List ℕ) (g : Prg) (s : List Bool) :
    (PostfixGuard.run vals g s).length ≤ s.length + g.length := by
  unfold PostfixGuard.run
  induction g generalizing s with
  | nil => simp
  | cons o g ih =>
      have h1 := step_length vals s o
      have h2 := ih (PostfixGuard.step vals s o)
      simp only [List.foldl_cons, List.length_cons]
      omega

theorem size_encBools (s : List Bool) : V.size (encBools s) ≤ 2 + 2 * s.length := by
  have := SB.size_list_le (s.map encB) 2 fun x hx => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    exact sizeBit b
  rw [List.length_map] at this
  unfold encBools
  omega

theorem pRun {e1 e2 : E} {vals : C → List ℕ} {g : C → Prg}
    (h1 : MB μ D R env e1 (fun a => encNats (vals a)))
    (h2 : MB μ D R env e2 (fun a => encG (g a))) :
    MB μ D R env (c2 .run e1 e2)
      (fun a => encBools (PostfixGuard.run (vals a) (g a) [])) := by
  refine call2 .run h1 h2 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encNats (vals a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .list ((g a).map encT)) fun _ => rfl
  have pg : Poly μ D (fun a => V.size (encG (g a))) := v1.vsize
  have pl : Poly μ D (fun a => (g a).length) :=
    pg.mono fun a _ => length_le_size encT _
  set acc : C → ℕ → V :=
    fun a i => encBools (PostfixGuard.run (vals a) ((g a).take i) []) with hacc
  have pacc : Poly (Lμ μ) (LD D (fun a => (g a).length))
      (fun q => V.size (acc q.1 q.2)) := by
    refine ((Poly.const 2).add ((Poly.const 2).mul (lp pl _))).mono fun q _ => ?_
    refine (size_encBools _).trans ?_
    have h1 := run_length (vals q.1) ((g q.1).take q.2) []
    have h2 : ((g q.1).take q.2).length ≤ (g q.1).length := List.length_take_le' _ _
    simp only [List.length_nil, Nat.zero_add] at h1
    omega
  have main : MB μ D R (fun a => [encNats (vals a), .list ((g a).map encT)]) runBody
      (fun a => acc a (g a).length) := by
    refine mfold (fun a => (g a).length) acc (mlenMap (enc := encT) v1)
      ((mnil pf).congr fun a _ => rfl) pacc fun fr => ?_
    have c0 := lc (R := R) fr
    have a1 := la (R := R) fr
    have x2 := lv (R := R) (acc := acc) (w := fun a => encNats (vals a)) fr 0
      fun _ => rfl
    have g3 := lv (R := R) (acc := acc) (w := fun a => .list ((g a).map encT)) fr 1
      fun _ => rfl
    have el := mnth (enc := encT) (xs := fun q : C × ℕ => g q.1)
      (w := fun q => (g q.1)[q.2]?.getD (0, 0, 0)) g3 c0
      (fun q hq => by
        have h1 : q.2 < (g q.1).length := hq.2
        simp [h1])
    refine (pStep x2 a1 el).congr fun q hq => ?_
    have h1 : q.2 < (g q.1).length := hq.2
    simp only [hacc, PostfixGuard.run, List.getElem?_eq_getElem h1, Option.getD_some]
    rw [List.take_succ_eq_append_getElem h1, List.foldl_append]
    rfl
  exact main.congr fun a _ => by simp [hacc]

theorem pExec {e1 e2 : E} {vals : C → List ℕ} {g : C → Prg}
    (h1 : MB μ D R env e1 (fun a => encNats (vals a)))
    (h2 : MB μ D R env e2 (fun a => encG (g a))) :
    MP μ D R env (c2 .exec e1 e2)
      (fun a => PostfixGuard.execute (vals a, g a) = true) := by
  refine call2 .exec h1 h2 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encNats (vals a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => encG (g a)) fun _ => rfl
  show MB μ D R _ execBody _
  refine mlet (pRun v0 v1) fun pf1 => ?_
  have s0 := vr (R := R) pf1 0
    (w := fun a => encBools (PostfixGuard.run (vals a) (g a) [])) fun _ => rfl
  exact mHeadD s0

end RegisterAutomata.PSpace.Mem
