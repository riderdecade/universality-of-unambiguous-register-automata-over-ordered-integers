import RegisterAutomata.PSpace.Membership.Matrix
import RegisterAutomata.Arithmetic.RawModResidue
import RegisterAutomata.Arithmetic.RawModCheck

/-! Modular matrix powers by repeated squaring, the residue test, and the loop
over all moduli. -/

namespace RegisterAutomata.PSpace.Mem

open RegisterAutomata
open RegisterAutomata.PSpace
open RegisterAutomata.PSpace.Lang
open RegisterAutomata.PSpace.Lang.Lib
open RegisterAutomata.PSpace.Lang.Examples
open RegisterAutomata.IntegerBinary RegisterAutomata.WireAutomaton RegisterAutomata.CompactWire

variable {C : Type} {μ : C → ℕ} {D : C → Prop} {R : C → ℕ} {env : C → List V}

/-! ### The recursion depth -/

theorem size_half_lt {n : ℕ} (h : 2 ≤ n) : (n / 2).size < n.size := by
  have h1 : n < 2 ^ n.size := Nat.lt_size_self n
  have h2 : 1 < n.size := Nat.lt_size.mpr (by simpa using h)
  have h3 : 2 ^ n.size = 2 * 2 ^ (n.size - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h4 : (n / 2).size ≤ n.size - 1 := Nat.size_le.mpr (by omega)
  omega

theorem log2_le_size (n : ℕ) : Nat.log2 n ≤ n.size := by
  by_cases h : n = 0
  · simp [h]
  · have h1 : n < 2 ^ n.size := Nat.lt_size_self n
    exact ((Nat.log2_lt h).mpr h1).le

theorem pLg {e : E} {x : C → ℕ} (h : MN μ D R env e x) :
    MN μ D R env (c1 .lg e) (fun a => Nat.log2 (x a) + 1) := by
  have px : Poly μ D (fun a => (x a).size) := SN.sizeP h
  set D2 : C × ℕ → Prop := fun q => D q.1 ∧ q.2 ≤ x q.1 with hD2
  set arg : C × ℕ → List V := fun q => [.nat q.2] with harg
  set out : C × ℕ → V := fun q => .nat (Nat.log2 q.2 + 1) with hout
  have lift : ∀ f : C → ℕ, Poly μ D f → Poly (fun q : C × ℕ => μ q.1) D2 (fun q => f q.1) :=
    fun f h => h.comap (fun q : C × ℕ => q.1) fun _ h => h.1
  have osize : ∀ a n, n ≤ x a → V.size (out (a, n)) ≤ (x a).size + 2 := by
    intro a n hn
    have h1 := nsize_le (Nat.log2 n + 1)
    have h2 := (log2_le_size n).trans (Nat.size_le_size hn)
    simp only [hout]
    omega
  have hmain : MB μ D R env (c1 .lg e) (fun a => out (a, x a)) := by
    refine mrec (β := ℕ) .lg arg out D2 (fun q => q.2.size) x (fun _ => rfl)
      (args1 h) (fun a ha => ⟨ha, le_rfl⟩) ?_ ?_ ?_ ?_
    · exact (lift _ px).mono fun q hq => Nat.size_le_size hq.2
    · refine ((lift _ px).add (Poly.const 3)).mono fun q hq => ?_
      have := Nat.size_le_size hq.2
      simp only [harg, frameSize, List.length_cons, List.length_nil, sizeCons, sizeNil,
        sizeNat]
      omega
    · exact ((lift _ px).add (Poly.const 2)).mono fun q hq => osize _ _ hq.2
    · intro pf
      have v0 := vr (R := RR) pf 0 (w := fun q => .nat q.1.2) fun _ => rfl
      refine (mite (mlt v0 (mN 2 pf)) (v1 := fun q => out q.1)
        (v2 := fun q => out q.1) ?_ ?_).congr fun q _ => ite_self _
      · refine (mN 1 (pf.restrict fun _ h => h.1)).congr fun q hq => ?_
        have h2 : ¬2 ≤ q.1.2 := by
          have := hq.2
          omega
        simp only [hout]
        rw [Nat.log2_def, if_neg h2]
      · set D' : (C × ℕ) × ℕ → Prop :=
          fun q => RD .lg μ arg out D2 (fun q => q.2.size) q ∧ ¬q.1.2 < 2 with hD'
        have v0' := res v0 (D' := D') fun _ h => h.1
        have pres : Poly (Rμ μ) D' (fun q => V.size (out (q.1.1, q.1.2 / 2))) := by
          have l : ∀ f : C → ℕ, Poly μ D f → Poly (Rμ μ) D' (fun q => f q.1.1) :=
            fun f h => h.comap (fun q : (C × ℕ) × ℕ => q.1.1) fun _ h => h.1.1.1
          exact ((l _ px).add (Poly.const 2)).mono fun q hq =>
            osize _ _ (le_trans (Nat.div_le_self _ _) hq.1.1.2)
        have two := mN (R := RR) (D := D') (env := Renv arg) 2
          (pf.restrict fun _ h => h.1)
        have hcall := mself (C := C) (β := ℕ) (μ := μ) .lg
          (es := [divX (v 0) (N 2)]) (R' := RR)
          (arg := arg) (res := out) (D2 := D2) (depth := fun q => q.2.size)
          id (fun q => (q.1.1, q.1.2 / 2))
          (args1 (mdiv v0' two fun _ _ => by omega)) (fun _ => rfl) pres
          (fun q hq => ⟨hq.1.2, ⟨hq.1.1.1, le_trans (Nat.div_le_self _ _) hq.1.1.2⟩,
            le_rfl, size_half_lt (by have := hq.2; omega), rfl⟩)
        refine (msucc (x := fun q => Nat.log2 (q.1.2 / 2) + 1) hcall).congr
          fun q hq => ?_
        have h2 : 2 ≤ q.1.2 := by
          have := hq.2
          omega
        simp only [hout]
        conv_rhs => rw [Nat.log2_def, if_pos h2]
  exact hmain

/-! ### Modular sums -/

theorem mSumMod {ne me te : E} {n m : C → ℕ} {f : C → ℕ → ℕ}
    (hn : MN μ D R env ne n) (pm : Poly μ D (fun a => (m a).size))
    (mpos : ∀ a, D a → 0 < m a)
    (hb : ∀ acc : C → ℕ → V,
      Poly (Lμ μ) (LD D n) (fun q => frameSize (Lenv env acc q)) →
      MN (Lμ μ) (LD D n) (LR R) (Lenv env acc) te (fun q => f q.1 q.2) ∧
      MN (Lμ μ) (LD D n) (LR R) (Lenv env acc) me (fun q => m q.1)) :
    MN μ D R env (sumModX ne me te) (fun a => RawMod.sum (f a) (m a) (n a)) := by
  set acc : C → ℕ → ℕ := fun a i => MatrixEntry.foldSum (f a) i 0 % m a with hacc
  have pacc : Poly (Lμ μ) (LD D n) (fun q => V.size (.nat (acc q.1 q.2))) :=
    sizeNatP ((lp pm n).mono fun q hq =>
      Nat.size_le_size (Nat.mod_lt _ (mpos _ hq.1)).le)
  refine (mfold n (fun a i => .nat (acc a i)) hn
    ((mN 0 hn.frame).congr fun a _ => by simp [hacc, MatrixEntry.foldSum]) pacc
    fun fr => ?_).congr fun a _ => rfl
  obtain ⟨ht, hm⟩ := hb (fun a i => .nat (acc a i)) fr
  have a1 := la (R := R) (acc := fun a i => .nat (acc a i)) fr
  refine (mmod (madd (x := fun q => acc q.1 q.2) a1 ht) hm
    fun q hq => mpos _ hq.1).congr fun q _ => ?_
  have e : MatrixEntry.foldSum (f q.1) (q.2 + 1) 0 =
      MatrixEntry.foldSum (f q.1) q.2 0 + f q.1 q.2 := by
    simp only [MatrixEntry.foldSum_eq, Nat.zero_add, Finset.sum_range_succ]
  simp only [hacc, e, Nat.mod_add_mod]

/-! ### Powers -/

/-- Fuel, exponent, row and column. -/
abbrev PIdx := ℕ × ℕ × ℕ × ℕ

section Power

variable (w : C → CompileArgs) (L m n : C → ℕ)

def powArg (q : C × PIdx) : List V :=
  [encW (w q.1), .nat (L q.1), .nat (m q.1), .nat (n q.1), .nat q.2.1,
    .nat q.2.2.1, .nat q.2.2.2.1, .nat q.2.2.2.2]

/-- The matrix being powered. -/
def mx (a : C) : ℕ → ℕ → ℕ := fun x y => squareEntry (w a, L a, x, y)

def powVal (q : C × PIdx) : ℕ :=
  RawMod.power (mx w L q.1) (m q.1) (n q.1) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2

def powOut (q : C × PIdx) : V := .nat (powVal w L m n q)

def powD (D : C → Prop) (F X I : C → ℕ) (q : C × PIdx) : Prop :=
  D q.1 ∧ q.2.1 ≤ F q.1 ∧ q.2.2.1 ≤ X q.1 ∧ q.2.2.2.1 ≤ I q.1 ∧ q.2.2.2.2 ≤ I q.1

structure PowH (μ : C → ℕ) (D : C → Prop) (F X I : C → ℕ) : Prop where
  hw : Poly μ D (fun a => V.size (encW (w a)))
  hL : Poly μ D (fun a => (L a).size)
  hm : Poly μ D (fun a => (m a).size)
  hn : Poly μ D (fun a => (n a).size)
  hX : Poly μ D (fun a => (X a).size)
  hI : Poly μ D (fun a => (I a).size)
  hF : Poly μ D F
  hk : SmallK μ D w
  Lpos : ∀ a, D a → 0 < L a
  mpos : ∀ a, D a → 0 < m a
  nI : ∀ a, D a → n a ≤ I a

theorem power_lt (M : ℕ → ℕ → ℕ) (m n fuel e i j : ℕ) (hm : 0 < m) :
    RawMod.power M m n fuel e i j < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
      simp only [RawMod.power]
      split
      · exact Nat.mod_lt _ hm
      · split <;> exact Nat.mod_lt _ hm

theorem pow_osize {F X I : C → ℕ} (H : PowH w L m n μ D F X I) (q : C × PIdx)
    (hq : D q.1) : V.size (powOut w L m n q) ≤ (m q.1).size + 1 := by
  rw [powOut, sizeNat]
  exact Nat.add_le_add_right (Nat.size_le_size (power_lt _ _ _ _ _ _ _ (H.mpos _ hq)).le) 1

/-- The recursive-call hypothesis of `power`. -/
abbrev PRec (μ : C → ℕ) (D : C → Prop) (F X I : C → ℕ) (q : (C × PIdx) × ℕ) : Prop :=
  Rec .power μ (powArg w L m n) (powOut w L m n) (powD D F X I) (fun q => q.2.1) q

theorem args8 {C' : Type} {μ' : C' → ℕ} {D' : C' → Prop} {R' : C' → ℕ}
    {env' : C' → List V} {e1 e2 e3 e4 e5 e6 e7 e8 : E}
    {x1 x2 x3 x4 x5 x6 x7 x8 : C' → V}
    (h1 : MB μ' D' R' env' e1 x1) (h2 : MB μ' D' R' env' e2 x2)
    (h3 : MB μ' D' R' env' e3 x3) (h4 : MB μ' D' R' env' e4 x4)
    (h5 : MB μ' D' R' env' e5 x5) (h6 : MB μ' D' R' env' e6 x6)
    (h7 : MB μ' D' R' env' e7 x7) (h8 : MB μ' D' R' env' e8 x8) :
    SBL Dec μ' D' R' env' [e1, e2, e3, e4, e5, e6, e7, e8]
      (fun a => [x1 a, x2 a, x3 a, x4 a, x5 a, x6 a, x7 a, x8 a]) :=
  SB.cons_list h1 (SB.cons_list h2 (SB.cons_list h3 (args5 h4 h5 h6 h7 h8)))

/-- The matrix square inside `power`, given the recursive calls. -/
theorem pMsq {F X I : C → ℕ} (H : PowH w L m n μ D F X I)
    {C' : Type} {D' : C' → Prop} {R' : C' → ℕ} {env' : C' → List V}
    (g : C' → (C × PIdx) × ℕ) {e1 e2 e3 e4 e5 e6 e7 e8 : E} {f ev x y : C' → ℕ}
    (h1 : MB (fun a => μ (g a).1.1) D' R' env' e1 (fun a => encW (w (g a).1.1)))
    (h2 : MN (fun a => μ (g a).1.1) D' R' env' e2 (fun a => L (g a).1.1))
    (h3 : MN (fun a => μ (g a).1.1) D' R' env' e3 (fun a => m (g a).1.1))
    (h4 : MN (fun a => μ (g a).1.1) D' R' env' e4 (fun a => n (g a).1.1))
    (h5 : MN (fun a => μ (g a).1.1) D' R' env' e5 f)
    (h6 : MN (fun a => μ (g a).1.1) D' R' env' e6 ev)
    (h7 : MN (fun a => μ (g a).1.1) D' R' env' e7 x)
    (h8 : MN (fun a => μ (g a).1.1) D' R' env' e8 y)
    (hg : ∀ a, D' a → PRec w L m n μ D F X I (g a) ∧ D (g a).1.1 ∧ R' a = (g a).2 ∧
      f a < (g a).1.2.1 ∧ f a ≤ F (g a).1.1 ∧ ev a ≤ X (g a).1.1 ∧
      x a ≤ I (g a).1.1 ∧ y a ≤ I (g a).1.1) :
    MN (fun a => μ (g a).1.1) D' R' env' (.call .msq [e1, e2, e3, e4, e5, e6, e7, e8])
      (fun a => RawMod.sum (fun z =>
        powVal w L m n ((g a).1.1, f a, ev a, x a, z) *
          powVal w L m n ((g a).1.1, f a, ev a, z, y a)) (m (g a).1.1) (n (g a).1.1)) := by
  refine mcall .msq (args8 h1 h2 h3 h4 h5 h6 h7 h8) 8 (fun _ => rfl) rfl fun pf => ?_
  set vals : C' → List V := fun a =>
    [encW (w (g a).1.1), .nat (L (g a).1.1), .nat (m (g a).1.1), .nat (n (g a).1.1),
      .nat (f a), .nat (ev a), .nat (x a), .nat (y a)] with hvals
  have n3 := vr (R := R') pf 3 (w := fun a => .nat (n (g a).1.1)) fun _ => rfl
  have pm : Poly (fun a => μ (g a).1.1) D' (fun a => (m (g a).1.1).size) :=
    H.hm.comap (fun a => (g a).1.1) fun a ha => (hg a ha).2.1
  show MB _ D' R' _ msqBody _
  refine mSumMod (n := fun a => n (g a).1.1) (m := fun a => m (g a).1.1)
    (f := fun a z => powVal w L m n ((g a).1.1, f a, ev a, x a, z) *
      powVal w L m n ((g a).1.1, f a, ev a, z, y a)) n3 pm
    (fun a ha => H.mpos _ (hg a ha).2.1) fun acc fr => ?_
  set cnt : C' → ℕ := fun a => n (g a).1.1 with hcnt
  have z0 := lc (R := R') fr
  have w2 := lv (R := R') (acc := acc) (w := fun a => encW (w (g a).1.1)) fr 0
    fun _ => rfl
  have L3 := lv (R := R') (acc := acc) (w := fun a => .nat (L (g a).1.1)) fr 1
    fun _ => rfl
  have m4 := lv (R := R') (acc := acc) (w := fun a => .nat (m (g a).1.1)) fr 2
    fun _ => rfl
  have n5 := lv (R := R') (acc := acc) (w := fun a => .nat (n (g a).1.1)) fr 3
    fun _ => rfl
  have f6 := lv (R := R') (acc := acc) (w := fun a => .nat (f a)) fr 4 fun _ => rfl
  have e7' := lv (R := R') (acc := acc) (w := fun a => .nat (ev a)) fr 5 fun _ => rfl
  have x8 := lv (R := R') (acc := acc) (w := fun a => .nat (x a)) fr 6 fun _ => rfl
  have y9 := lv (R := R') (acc := acc) (w := fun a => .nat (y a)) fr 7 fun _ => rfl
  have pw : ∀ b : C' × ℕ → C × PIdx, (∀ q, (b q).1 = (g q.1).1.1) →
      Poly (Lμ fun a => μ (g a).1.1) (LD D' cnt)
        (fun q => V.size (powOut w L m n (b q))) := by
    intro b hb
    refine ((lp pm cnt).add (Poly.const 1)).mono fun q hq => ?_
    have h := pow_osize w L m n H (b q) (by rw [hb]; exact (hg _ hq.1).2.1)
    rwa [hb] at h
  have call : ∀ (es : List E) (b : C' × ℕ → C × PIdx),
      SBL Dec (Lμ fun a => μ (g a).1.1) (LD D' cnt) (LR R') (Lenv vals acc) es
        (fun q => powArg w L m n (b q)) →
      (∀ q, (b q).1 = (g q.1).1.1) →
      (∀ q, LD D' cnt q → powD D F X I (b q) ∧ (b q).2.1 < (g q.1).1.2.1) →
      MN (Lμ fun a => μ (g a).1.1) (LD D' cnt) (LR R') (Lenv vals acc)
        (.call .power es) (fun q => powVal w L m n (b q)) := by
    intro es b hes hb hd
    exact mself (C := C) (β := PIdx) (μ := μ) .power (R' := LR R')
      (arg := powArg w L m n) (res := powOut w L m n) (D2 := powD D F X I)
      (depth := fun q => q.2.1) (fun q => g q.1) b hes (fun _ => rfl) (pw b hb)
      (fun q hq => ⟨(hg _ hq.1).1, (hd q hq).1, by rw [hb], (hd q hq).2,
        ((hg _ hq.1).2.2.1).symm⟩)
  have c1' := call [v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 0]
    (fun q => ((g q.1).1.1, f q.1, ev q.1, x q.1, q.2))
    (args8 w2 L3 m4 n5 f6 e7' x8 z0) (fun _ => rfl) (fun q hq => by
      have h := hg _ hq.1
      have hz : q.2 < n (g q.1).1.1 := hq.2
      exact ⟨⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        hz.le.trans (H.nI _ h.2.1)⟩, h.2.2.2.1⟩)
  have c2' := call [v 2, v 3, v 4, v 5, v 6, v 7, v 0, v 9]
    (fun q => ((g q.1).1.1, f q.1, ev q.1, q.2, y q.1))
    (args8 w2 L3 m4 n5 f6 e7' z0 y9) (fun _ => rfl) (fun q hq => by
      have h := hg _ hq.1
      have hz : q.2 < n (g q.1).1.1 := hq.2
      exact ⟨⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, hz.le.trans (H.nI _ h.2.1),
        h.2.2.2.2.2.2.2⟩, h.2.2.2.1⟩)
  exact ⟨mmul c1' c2', m4⟩

end Power

section
attribute [local irreducible] RawMod.power squareEntry

theorem pPower {e1 e2 e3 e4 e5 e6 e7 e8 : E} {w : C → CompileArgs}
    {L m n f x i j : C → ℕ}
    (h1 : MB μ D R env e1 (fun a => encW (w a))) (h2 : MN μ D R env e2 L)
    (h3 : MN μ D R env e3 m) (h4 : MN μ D R env e4 n) (h5 : MN μ D R env e5 f)
    (h6 : MN μ D R env e6 x) (h7 : MN μ D R env e7 i) (h8 : MN μ D R env e8 j)
    (hk : SmallK μ D w) (hL : ∀ a, D a → 0 < L a) (hm : ∀ a, D a → 0 < m a)
    (hf : Poly μ D f) :
    MN μ D R env (.call .power [e1, e2, e3, e4, e5, e6, e7, e8])
      (fun a => RawMod.power (mx w L a) (m a) (n a) (f a) (x a) (i a) (j a)) := by
  set I : C → ℕ := fun a => i a + j a + n a with hI
  have pI : Poly μ D (fun a => (I a).size) :=
    SN.sizeP (madd (madd h7 h8) h4)
  have H : PowH w L m n μ D f x I :=
    ⟨h1.vsize, SN.sizeP h2, SN.sizeP h3, SN.sizeP h4, SN.sizeP h6, pI, hf, hk, hL, hm,
      fun a _ => Nat.le_add_left _ _⟩
  have hmain : MB μ D R env (.call .power [e1, e2, e3, e4, e5, e6, e7, e8])
      (fun a => powOut w L m n (a, f a, x a, i a, j a)) := by
    have lift : ∀ g : C → ℕ, Poly μ D g →
        Poly (fun q : C × PIdx => μ q.1) (powD D f x I) (fun q => g q.1) :=
      fun g h => h.comap (fun q : C × PIdx => q.1) fun _ h => h.1
    refine mrec (β := PIdx) .power (powArg w L m n) (powOut w L m n) (powD D f x I)
      (fun q => q.2.1) (fun a => (f a, x a, i a, j a)) (fun _ => rfl)
      (args8 h1 h2 h3 h4 h5 h6 h7 h8)
      (fun a ha => ⟨ha, le_rfl, le_rfl, by simp only [hI]; omega,
        by simp only [hI]; omega⟩) ?_ ?_ ?_ ?_
    · exact (lift _ hf).mono fun q hq => hq.2.1
    · refine ((((((((lift _ H.hw).add (lift _ H.hL)).add (lift _ H.hm)).add
        (lift _ H.hn)).add (lift _ hf)).add (lift _ H.hX)).add
        ((Poly.const 2).mul (lift _ H.hI))).add (Poly.const 20)).mono fun q hq => ?_
      have a := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hq.2.1
      have b := Nat.size_le_size hq.2.2.1
      have c := Nat.size_le_size hq.2.2.2.1
      have d := Nat.size_le_size hq.2.2.2.2
      simp only [powArg, frameSize, List.length_cons, List.length_nil, sizeCons,
        sizeNil, sizeNat]
      omega
    · exact ((lift _ H.hm).add (Poly.const 1)).mono fun q hq =>
        pow_osize w L m n H q hq.1
    · intro pf
      have v0 := vr (R := RR) pf 0 (w := fun q => encW (w q.1.1)) fun _ => rfl
      have v1 := vr (R := RR) pf 1 (w := fun q => .nat (L q.1.1)) fun _ => rfl
      have v2 := vr (R := RR) pf 2 (w := fun q => .nat (m q.1.1)) fun _ => rfl
      have v3 := vr (R := RR) pf 3 (w := fun q => .nat (n q.1.1)) fun _ => rfl
      have v4 := vr (R := RR) pf 4 (w := fun q => .nat q.1.2.1) fun _ => rfl
      have v5 := vr (R := RR) pf 5 (w := fun q => .nat q.1.2.2.1) fun _ => rfl
      have v6 := vr (R := RR) pf 6 (w := fun q => .nat q.1.2.2.2.1) fun _ => rfl
      have v7 := vr (R := RR) pf 7 (w := fun q => .nat q.1.2.2.2.2) fun _ => rfl
      have delta : MN (Rμ μ)
          (RD .power μ (powArg w L m n) (powOut w L m n) (powD D f x I)
            (fun q => q.2.1)) RR (Renv (powArg w L m n)) (modX (eqX (v 6) (v 7)) (v 2))
          (fun q => (if q.1.2.2.2.1 = q.1.2.2.2.2 then 1 else 0) % m q.1.1) :=
        mmod (meq v6 v7) v2 fun q hq => hm _ hq.1.1
      have two := mN (R := RR) 2 pf
      have half := mdiv v5 two fun _ _ => by omega
      have parity := mmod v5 two fun _ _ => by omega
      refine (mite (misZero v4) (v1 := fun q => powOut w L m n q.1)
        (v2 := fun q => powOut w L m n q.1) ?_ ?_).congr fun q _ => ite_self _
      · refine (res delta fun _ h => h.1).congr fun q hq => ?_
        simp only [powOut, powVal, hq.2, RawMod.power]
      refine (mite (res (misZero v5) fun _ h => h.1) (v1 := fun q => powOut w L m n q.1)
        (v2 := fun q => powOut w L m n q.1) ?_ ?_).congr fun q _ => ite_self _
      · refine (res delta fun _ h => h.1.1).congr fun q hq => ?_
        obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero hq.1.2
        simp only [powOut, powVal, hk', RawMod.power, hq.2, if_true]
      refine (mite (res (misZero parity) fun _ h => h.1.1)
        (v1 := fun q => powOut w L m n q.1) (v2 := fun q => powOut w L m n q.1) ?_ ?_
        ).congr fun q _ => ite_self _
      · have r : ∀ {e : E} {y : (C × PIdx) × ℕ → V},
            MB (Rμ μ) (RD .power μ (powArg w L m n) (powOut w L m n) (powD D f x I)
              (fun q => q.2.1)) RR (Renv (powArg w L m n)) e y →
            MB (Rμ μ) (fun q => ((RD .power μ (powArg w L m n) (powOut w L m n)
              (powD D f x I) (fun q => q.2.1) q ∧ ¬q.1.2.1 = 0) ∧ ¬q.1.2.2.1 = 0) ∧
              q.1.2.2.1 % 2 = 0) RR (Renv (powArg w L m n)) e y :=
          fun h => res h fun _ h => h.1.1.1
        have sq := pMsq w L m n H (g := id) (r v0) (r v1) (r v2) (r v3) (r (mpred v4))
          (r half) (r v6) (r v7) (fun q hq => by
            have h := hq.1.1.1
            have h0 : q.1.2.1 ≠ 0 := hq.1.1.2
            refine ⟨h.2, h.1.1, rfl, ?_, ?_, ?_, h.1.2.2.2.1, h.1.2.2.2.2⟩
            · show q.1.2.1 - 1 < q.1.2.1
              omega
            · exact le_trans (Nat.sub_le _ _) h.1.2.1
            · exact le_trans (Nat.div_le_self _ _) h.1.2.2.1)
        refine sq.congr fun q hq => ?_
        obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero hq.1.1.2
        have h0 : ¬q.1.2.2.1 = 0 := hq.1.2
        have h2 : q.1.2.2.1 % 2 = 0 := hq.2
        simp only [powOut, powVal, id, hk', RawMod.power, h0, h2, if_true, if_false,
          Nat.succ_eq_add_one, Nat.add_sub_cancel]
      · set D' : (C × PIdx) × ℕ → Prop :=
          fun q => ((RD .power μ (powArg w L m n) (powOut w L m n)
            (powD D f x I) (fun q => q.2.1) q ∧ ¬q.1.2.1 = 0) ∧ ¬q.1.2.2.1 = 0) ∧
            ¬q.1.2.2.1 % 2 = 0 with hD'
        have r : ∀ {e : E} {y : (C × PIdx) × ℕ → V},
            MB (Rμ μ) (RD .power μ (powArg w L m n) (powOut w L m n) (powD D f x I)
              (fun q => q.2.1)) RR (Renv (powArg w L m n)) e y →
            MB (Rμ μ) D' RR (Renv (powArg w L m n)) e y :=
          fun h => res h fun _ h => h.1.1.1
        have pm : Poly (Rμ μ) D' (fun q => (m q.1.1).size) :=
          H.hm.comap (fun q : (C × PIdx) × ℕ => q.1.1) fun _ h => h.1.1.1.1.1
        refine (mSumMod (n := fun q => n q.1.1) (m := fun q => m q.1.1)
          (f := fun q z => RawMod.sum (fun y =>
              powVal w L m n (q.1.1, q.1.2.1 - 1, q.1.2.2.1 / 2, q.1.2.2.2.1, y) *
              powVal w L m n (q.1.1, q.1.2.1 - 1, q.1.2.2.1 / 2, y, z))
              (m q.1.1) (n q.1.1) *
            (mx w L q.1.1 z q.1.2.2.2.2 % m q.1.1)) (r v3) pm
          (fun q hq => hm _ hq.1.1.1.1.1) fun acc fr => ?_).congr fun q hq => ?_
        · set cnt : (C × PIdx) × ℕ → ℕ := fun q => n q.1.1 with hcnt
          have z0 := lc (R := RR) fr
          have w2 := lv (R := RR) (acc := acc) (w := fun q => encW (w q.1.1)) fr 0
            fun _ => rfl
          have L3 := lv (R := RR) (acc := acc) (w := fun q => .nat (L q.1.1)) fr 1
            fun _ => rfl
          have m4 := lv (R := RR) (acc := acc) (w := fun q => .nat (m q.1.1)) fr 2
            fun _ => rfl
          have n5 := lv (R := RR) (acc := acc) (w := fun q => .nat (n q.1.1)) fr 3
            fun _ => rfl
          have f6 := lv (R := RR) (acc := acc) (w := fun q => .nat q.1.2.1) fr 4
            fun _ => rfl
          have e7' := lv (R := RR) (acc := acc) (w := fun q => .nat q.1.2.2.1) fr 5
            fun _ => rfl
          have i8 := lv (R := RR) (acc := acc) (w := fun q => .nat q.1.2.2.2.1) fr 6
            fun _ => rfl
          have j9 := lv (R := RR) (acc := acc) (w := fun q => .nat q.1.2.2.2.2) fr 7
            fun _ => rfl
          have two' := mN (R := LR RR) 2 fr
          have sq := pMsq w L m n H (g := fun q : ((C × PIdx) × ℕ) × ℕ => q.1)
            w2 L3 m4 n5 (mpred f6) (mdiv e7' two' fun _ _ => by omega) i8 z0
            (fun q hq => by
              have h := hq.1.1.1.1
              have h0 : q.1.1.2.1 ≠ 0 := hq.1.1.1.2
              have hz : q.2 < n q.1.1.1 := hq.2
              refine ⟨h.2, h.1.1, rfl, ?_, ?_, ?_, h.1.2.2.2.1,
                hz.le.trans (H.nI _ h.1.1)⟩
              · show q.1.1.2.1 - 1 < q.1.1.2.1
                omega
              · exact le_trans (Nat.sub_le _ _) h.1.2.1
              · exact le_trans (Nat.div_le_self _ _) h.1.2.2.1)
          have hk' : SmallK (Lμ (Rμ μ)) (LD D' cnt) (fun q => w q.1.1.1) :=
            H.hk.comap (fun q : ((C × PIdx) × ℕ) × ℕ => q.1.1.1)
              fun _ h => h.1.1.1.1.1.1
          have se := pSquare w2 L3 z0 j9 hk' fun q hq => hL _ hq.1.1.1.1.1.1
          exact ⟨mmul sq (mmod se m4 fun q hq => hm _ hq.1.1.1.1.1.1), m4⟩
        · obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero hq.1.1.2
          have h0 : ¬q.1.2.2.1 = 0 := hq.1.2
          have h2 : ¬q.1.2.2.1 % 2 = 0 := hq.2
          simp only [powOut, powVal, hk', RawMod.power, h0, h2, if_false,
            Nat.succ_eq_add_one, Nat.add_sub_cancel]
  exact hmain

end

/-! ### The residue test -/

theorem pResI {e1 e2 e3 e4 e5 e6 : E} {w : C → CompileArgs} {L m n x j : C → ℕ}
    (h1 : MB μ D R env e1 (fun a => encW (w a))) (h2 : MN μ D R env e2 L)
    (h3 : MN μ D R env e3 m) (h4 : MN μ D R env e4 n) (h5 : MN μ D R env e5 x)
    (h6 : MN μ D R env e6 j)
    (hk : SmallK μ D w) (hL : ∀ a, D a → 0 < L a) (hm : ∀ a, D a → 0 < m a) :
    MN μ D R env (.call .resI [e1, e2, e3, e4, e5, e6])
      (fun a => RawMod.sum (fun i => (initialResidue (w a, L a, i) (m a) % m a) *
        RawMod.entry (mx w L a) (m a) (n a) (x a) i (j a)) (m a) (n a)) := by
  refine mcall .resI (SB.cons_list h1 (args5 h2 h3 h4 h5 h6)) 6 (fun _ => rfl) rfl
    fun pf => ?_
  have v3 := vr (R := R) pf 3 (w := fun a => .nat (n a)) fun _ => rfl
  show MB μ D R _ resIBody _
  refine mSumMod (n := n) (m := m)
    (f := fun a i => (initialResidue (w a, L a, i) (m a) % m a) *
      RawMod.entry (mx w L a) (m a) (n a) (x a) i (j a)) v3 (SN.sizeP h3) hm
    fun acc fr => ?_
  have i0 := lc (R := R) fr
  have w2 := lv (R := R) (acc := acc) (w := fun a => encW (w a)) fr 0 fun _ => rfl
  have L3 := lv (R := R) (acc := acc) (w := fun a => .nat (L a)) fr 1 fun _ => rfl
  have m4 := lv (R := R) (acc := acc) (w := fun a => .nat (m a)) fr 2 fun _ => rfl
  have n5 := lv (R := R) (acc := acc) (w := fun a => .nat (n a)) fr 3 fun _ => rfl
  have x6 := lv (R := R) (acc := acc) (w := fun a => .nat (x a)) fr 4 fun _ => rfl
  have j7 := lv (R := R) (acc := acc) (w := fun a => .nat (j a)) fr 5 fun _ => rfl
  have hk' : SmallK (Lμ μ) (LD D n) (fun q => w q.1) := lp hk n
  have hL' : ∀ q : C × ℕ, LD D n q → 0 < L q.1 := fun q h => hL _ h.1
  have hm' : ∀ q : C × ℕ, LD D n q → 0 < m q.1 := fun q h => hm _ h.1
  have px : Poly (Lμ μ) (LD D n) (fun q => Nat.log2 (x q.1) + 1) :=
    ((lp (SN.sizeP h5) n).add (Poly.const 1)).mono fun q _ =>
      Nat.add_le_add_right (log2_le_size _) 1
  have u := pInitRes w2 L3 i0 m4 hk' hm'
  have pw := pPower w2 L3 m4 n5 (pLg x6) x6 i0 j7 hk' hL' hm' px
  exact ⟨mmul (mmod u m4 hm') pw, m4⟩

theorem pResJ {e1 e2 e3 e4 e5 : E} {w : C → CompileArgs} {L m n x : C → ℕ}
    (h1 : MB μ D R env e1 (fun a => encW (w a))) (h2 : MN μ D R env e2 L)
    (h3 : MN μ D R env e3 m) (h4 : MN μ D R env e4 n) (h5 : MN μ D R env e5 x)
    (hk : SmallK μ D w) (hL : ∀ a, D a → 0 < L a) (hm : ∀ a, D a → 0 < m a) :
    MN μ D R env (c5 .resJ e1 e2 e3 e4 e5)
      (fun a => RawMod.sum (fun j =>
        RawMod.sum (fun i => (initialResidue (w a, L a, i) (m a) % m a) *
          RawMod.entry (mx w L a) (m a) (n a) (x a) i j) (m a) (n a) *
        (finalResidue (w a, L a, j) (m a) % m a)) (m a) (n a)) := by
  refine call5 .resJ h1 h2 h3 h4 h5 rfl fun pf => ?_
  have v3 := vr (R := R) pf 3 (w := fun a => .nat (n a)) fun _ => rfl
  show MB μ D R _ resJBody _
  refine mSumMod (n := n) (m := m)
    (f := fun a j => RawMod.sum (fun i => (initialResidue (w a, L a, i) (m a) % m a) *
        RawMod.entry (mx w L a) (m a) (n a) (x a) i j) (m a) (n a) *
      (finalResidue (w a, L a, j) (m a) % m a)) v3 (SN.sizeP h3) hm fun acc fr => ?_
  have j0 := lc (R := R) fr
  have w2 := lv (R := R) (acc := acc) (w := fun a => encW (w a)) fr 0 fun _ => rfl
  have L3 := lv (R := R) (acc := acc) (w := fun a => .nat (L a)) fr 1 fun _ => rfl
  have m4 := lv (R := R) (acc := acc) (w := fun a => .nat (m a)) fr 2 fun _ => rfl
  have n5 := lv (R := R) (acc := acc) (w := fun a => .nat (n a)) fr 3 fun _ => rfl
  have x6 := lv (R := R) (acc := acc) (w := fun a => .nat (x a)) fr 4 fun _ => rfl
  have hk' : SmallK (Lμ μ) (LD D n) (fun q => w q.1) := lp hk n
  have hL' : ∀ q : C × ℕ, LD D n q → 0 < L q.1 := fun q h => hL _ h.1
  have hm' : ∀ q : C × ℕ, LD D n q → 0 < m q.1 := fun q h => hm _ h.1
  have inner := pResI w2 L3 m4 n5 x6 j0 hk' hL' hm'
  have f := pFinRes w2 L3 j0 m4 hk' hm'
  exact ⟨mmul inner (mmod f m4 hm'), m4⟩

theorem pResidue {e1 e2 e3 e4 : E} {w : C → CompileArgs} {L m n : C → ℕ}
    (h1 : MB μ D R env e1 (fun a => encW (w a))) (h2 : MN μ D R env e2 L)
    (h3 : MN μ D R env e3 m) (h4 : MN μ D R env e4 n)
    (hk : SmallK μ D w) (hL : ∀ a, D a → 0 < L a) (hm : ∀ a, D a → 0 < m a) :
    MN μ D R env (c4 .residue e1 e2 e3 e4)
      (fun a => RawMod.residue (mx w L a)
        (fun i => initialResidue (w a, L a, i) (m a))
        (fun j => finalResidue (w a, L a, j) (m a)) (m a) (n a) (L a)) := by
  refine call4 .residue h1 h2 h3 h4 rfl fun pf => ?_
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (L a)) fun _ => rfl
  show MB μ D R _ residueBody _
  have count := msucc v1
  refine mSumMod (n := fun a => L a + 1) (m := m)
    (f := fun a x => RawMod.sum (fun j =>
      RawMod.sum (fun i => (initialResidue (w a, L a, i) (m a) % m a) *
        RawMod.entry (mx w L a) (m a) (n a) x i j) (m a) (n a) *
      (finalResidue (w a, L a, j) (m a) % m a)) (m a) (n a)) count (SN.sizeP h3) hm
    fun acc fr => ?_
  set cnt : C → ℕ := fun a => L a + 1 with hcnt
  have x0 := lc (R := R) fr
  have w2 := lv (R := R) (acc := acc) (w := fun a => encW (w a)) fr 0 fun _ => rfl
  have L3 := lv (R := R) (acc := acc) (w := fun a => .nat (L a)) fr 1 fun _ => rfl
  have m4 := lv (R := R) (acc := acc) (w := fun a => .nat (m a)) fr 2 fun _ => rfl
  have n5 := lv (R := R) (acc := acc) (w := fun a => .nat (n a)) fr 3 fun _ => rfl
  have hk' : SmallK (Lμ μ) (LD D cnt) (fun q => w q.1) := lp hk cnt
  have hL' : ∀ q : C × ℕ, LD D cnt q → 0 < L q.1 := fun q h => hL _ h.1
  have hm' : ∀ q : C × ℕ, LD D cnt q → 0 < m q.1 := fun q h => hm _ h.1
  exact ⟨pResJ w2 L3 m4 n5 x0 hk' hL' hm', m4⟩

theorem pCheckThrough {e1 e2 e3 e4 : E} {w : C → CompileArgs} {L n cnt : C → ℕ}
    (h1 : MB μ D R env e1 (fun a => encW (w a))) (h2 : MN μ D R env e2 L)
    (h3 : MN μ D R env e3 n) (h4 : MN μ D R env e4 cnt)
    (hk : SmallK μ D w) (hL : ∀ a, D a → 0 < L a) :
    MP μ D R env (c4 .checkT e1 e2 e3 e4)
      (fun a => RawMod.checkThrough (mx w L a)
        (fun m i => initialResidue (w a, L a, i) m)
        (fun m i => finalResidue (w a, L a, i) m) (n a) (L a) (cnt a) = true) := by
  refine call4 .checkT h1 h2 h3 h4 rfl fun pf => ?_
  have v3 := vr (R := R) pf 3 (w := fun a => .nat (cnt a)) fun _ => rfl
  set ok : C → ℕ → ℕ := fun a c =>
    if RawMod.checkThrough (mx w L a) (fun m i => initialResidue (w a, L a, i) m)
      (fun m i => finalResidue (w a, L a, i) m) (n a) (L a) c = true then 1 else 0
    with hok
  have pacc : Poly (Lμ μ) (LD D cnt) (fun q => V.size (.nat (ok q.1 q.2))) :=
    (Poly.const 2).mono fun q _ => by
      simp only [hok]
      split
      · rw [sizeOne]
      · rw [sizeZero]; omega
  show MB μ D R _ checkTBody _
  refine (mfold cnt (fun a c => .nat (ok a c)) v3
    ((mN 1 pf).congr fun a _ => by simp [hok, RawMod.checkThrough]) pacc
    fun fr => ?_).congr fun a _ => rfl
  set A : C → ℕ → V := fun a c => .nat (ok a c)
  have c0 := lc (R := R) fr
  have a1 := la (R := R) fr
  have w2 := lv (R := R) (acc := A) (w := fun a => encW (w a)) fr 0 fun _ => rfl
  have L3 := lv (R := R) (acc := A) (w := fun a => .nat (L a)) fr 1 fun _ => rfl
  have n4 := lv (R := R) (acc := A) (w := fun a => .nat (n a)) fr 2 fun _ => rfl
  have hk' : SmallK (Lμ μ) (LD D cnt) (fun q => w q.1) := lp hk cnt
  have hL' : ∀ q : C × ℕ, LD D cnt q → 0 < L q.1 := fun q h => hL _ h.1
  have r := pResidue w2 L3 (msucc c0) n4 hk' hL' fun _ _ => Nat.succ_pos _
  refine (mite (misZero r) (res a1 fun _ h => h.1)
    (mN 0 (fr.restrict fun _ h => h.1))).congr fun q _ => ?_
  simp only [A, hok, RawMod.checkThrough, Bool.and_eq_true, decide_eq_true_eq]
  have em : mx (fun a : C × ℕ => w a.1) (fun a => L a.1) q = mx w L q.1 := rfl
  rw [em]
  by_cases h : RawMod.residue (mx w L q.1)
      (fun i => initialResidue (w q.1, L q.1, i) (q.2 + 1))
      (fun j => finalResidue (w q.1, L q.1, j) (q.2 + 1)) (q.2 + 1) (n q.1) (L q.1) = 0
  · simp [h]
  · simp [h]

/-! ### The cutoff -/

theorem pFormBound {e : E} {x : C → ℕ} (h : MN μ D R env e x) (hx : Poly μ D x) :
    MN μ D R env (c1 .formBound e) (fun a => OrderedAtoms.formBound (x a)) := by
  refine call1 .formBound h rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => .nat (x a)) fun _ => rfl
  have d := madd v0 v0
  have pe : Poly μ D (fun a => (x a + x a) * x a) := (hx.add hx).mul hx
  have ps : Poly μ D (fun a => x a + x a + 1) := (hx.add hx).add (Poly.const 1)
  refine (mmul (mmul (msucc d) (mpow (mN 3 pf) (mmul d v0) pe))
    (mfact (msucc d) ps)).congr fun a _ => ?_
  have e : x a + x a = 2 * x a := by omega
  simp only [OrderedAtoms.formBound, e]

theorem pConfigBound {e1 e2 : E} {q k : C → ℕ} (h1 : MN μ D R env e1 q)
    (h2 : MN μ D R env e2 k) (hk : Poly μ D k) :
    MN μ D R env (c2 .configBound e1 e2) (fun a => OrderedAtoms.configBound (q a) (k a)) := by
  refine call2 .configBound h1 h2 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => .nat (q a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (k a)) fun _ => rfl
  exact mmul (mmul v0 (mpow (msucc v1) v1 hk)) (pFormBound v1 hk)

theorem pEquivBound {e1 e2 e3 e4 : E} {q1 k1 q2 k2 : C → ℕ}
    (h1 : MN μ D R env e1 q1) (h2 : MN μ D R env e2 k1) (h3 : MN μ D R env e3 q2)
    (h4 : MN μ D R env e4 k2) (hk1 : Poly μ D k1) (hk2 : Poly μ D k2) :
    MN μ D R env (c4 .equivB e1 e2 e3 e4)
      (fun a => Dense.equivalenceBound (q1 a) (k1 a) (q2 a) (k2 a)) := by
  refine call4 .equivB h1 h2 h3 h4 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => .nat (q1 a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (k1 a)) fun _ => rfl
  have v2 := vr (R := R) pf 2 (w := fun a => .nat (q2 a)) fun _ => rfl
  have v3 := vr (R := R) pf 3 (w := fun a => .nat (k2 a)) fun _ => rfl
  exact madd (pConfigBound v2 v3 hk2) (pConfigBound v0 v1 hk1)

/-- The representative bound used by the decision procedure. -/
def cut (w : CompileArgs) : ℕ :=
  Dense.equivalenceBound (controlSize w) (registerCount w) 2 1

theorem cut_pos (w : CompileArgs) : 0 < cut w := by
  have : 0 < OrderedAtoms.configBound 2 1 := by
    simp [OrderedAtoms.configBound, OrderedAtoms.formBound, Nat.factorial]
  unfold cut Dense.equivalenceBound
  omega

theorem pDecision {e : E} {w : C → CompileArgs}
    (h : MB μ D R env e (fun a => encW (w a))) (hk : SmallK μ D w) :
    MP μ D R env (c1 .decision e) (fun a => modularCheck (w a, cut (w a)) = true) := by
  refine call1 .decision h rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encW (w a)) fun _ => rfl
  have two := mN (R := R) 2 pf
  have one := mN (R := R) 1 pf
  have L := pEquivBound (pControlSize v0 hk) (aRegs v0) two one (smallRegs hk)
    (Poly.const 1)
  show MB μ D R _ decisionBody _
  refine mlet L fun pf1 => ?_
  have l0 := vr (R := R) pf1 0 (w := fun a => .nat (cut (w a))) fun _ => rfl
  have u1 := vr (R := R) pf1 1 (w := fun a => encW (w a)) fun _ => rfl
  refine mlet (pPairConfigs u1 l0 hk) fun pf2 => ?_
  have m0 := vr (R := R) pf2 0 (w := fun a => .nat (pairConfigs (w a, cut (w a))))
    fun _ => rfl
  have l1 := vr (R := R) pf2 1 (w := fun a => .nat (cut (w a))) fun _ => rfl
  have u2 := vr (R := R) pf2 2 (w := fun a => encW (w a)) fun _ => rfl
  have count := mmul (mN 4 pf2) (msucc (mmul (msucc l1)
    (madd (mmul (pAlphabetSize u2) l1) (mN 2 pf2))))
  exact pCheckThrough u2 l1 (mmul m0 m0) count hk fun a _ => cut_pos _

end RegisterAutomata.PSpace.Mem
