import RegisterAutomata.PSpace.Membership.Guard
import RegisterAutomata.Compact.CompactWireModular

/-! Entries of the squared transition matrix and the two boundary vectors. -/

namespace RegisterAutomata.PSpace.Mem

open RegisterAutomata
open RegisterAutomata.PSpace
open RegisterAutomata.PSpace.Lang
open RegisterAutomata.PSpace.Lang.Lib
open RegisterAutomata.PSpace.Lang.Examples
open RegisterAutomata.IntegerBinary RegisterAutomata.WireAutomaton RegisterAutomata.CompactWire

variable {C : Type} {μ : C → ℕ} {D : C → Prop} {R : C → ℕ} {env : C → List V}

/-- The register count of the compiled machine is polynomially bounded. -/
abbrev SmallK (μ : C → ℕ) (D : C → Prop) (w : C → CompileArgs) : Prop :=
  Poly μ D (fun a => (w a).2.2.1.2.1)

theorem smallRegs {w : C → CompileArgs} (h : SmallK μ D w) :
    Poly μ D (fun a => registerCount (w a)) := h.add (Poly.const 1)

theorem pValues {ei eo en ec : E} {inp : C → ℕ} {old new c : C → List ℕ}
    (hi : MN μ D R env ei inp) (ho : MB μ D R env eo (fun a => encNats (old a)))
    (hn : MB μ D R env en (fun a => encNats (new a)))
    (hc : MB μ D R env ec (fun a => encNats (c a))) :
    MB μ D R env (valuesX ec ei eo en)
      (fun a => encNats (values (c a) (inp a) (old a) (new a))) := by
  have inner := pAppend (enc := fun n : ℕ => V.nat n) hn hc
  have outer := pAppend (enc := fun n : ℕ => V.nat n) ho inner
  refine (mcons (x := fun a => .nat (inp a))
    (xs := fun a => (old a ++ (new a ++ c a)).map fun n : ℕ => V.nat n) hi outer).congr
    fun a _ => ?_
  simp [encNats, values]

theorem pEnabled {e1 e2 e3 e4 e5 : E} {w : C → CompileArgs} {L x p t : C → ℕ}
    (h1 : MB μ D R env e1 (fun a => encW (w a))) (h2 : MN μ D R env e2 L)
    (h3 : MN μ D R env e3 x) (h4 : MN μ D R env e4 p) (h5 : MN μ D R env e5 t)
    (hk : SmallK μ D w) (hL : ∀ a, D a → 0 < L a) :
    MP μ D R env (c5 .enabled e1 e2 e3 e4 e5)
      (fun a => enabledEntry (w a, L a, x a, p a, t a) = true) := by
  refine call5 .enabled h1 h2 h3 h4 h5 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encW (w a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (L a)) fun _ => rfl
  have v2 := vr (R := R) pf 2 (w := fun a => .nat (x a)) fun _ => rfl
  have v3 := vr (R := R) pf 3 (w := fun a => .nat (p a)) fun _ => rfl
  have v4 := vr (R := R) pf 4 (w := fun a => .nat (t a)) fun _ => rfl
  have k := aRegs v0
  have pk := smallRegs hk
  have vals := pValues (msucc (mmod v2 v1 hL)) (pDenseValues k v1 v3 pk)
    (pDenseValues k v1 v4 pk) (c := fun _ => []) (mnil pf)
  have g := pGuardEntry v0 (pDenseControl k v1 v3 pk) (mdiv v2 v1 hL)
    (pDenseControl k v1 v4 pk) hk
  exact pExec vals g

theorem pCheckerEnabled {e1 e2 e3 e4 e5 : E} {s : C → WireSpec} {L x p t : C → ℕ}
    (h1 : MB μ D R env e1 (fun a => encSpec (s a))) (h2 : MN μ D R env e2 L)
    (h3 : MN μ D R env e3 x) (h4 : MN μ D R env e4 p) (h5 : MN μ D R env e5 t)
    (hL : ∀ a, D a → 0 < L a) :
    MP μ D R env (c5 .checkerEnabled e1 e2 e3 e4 e5)
      (fun a => checkerEnabled (s a, L a, x a, p a, t a) = true) := by
  refine call5 .checkerEnabled h1 h2 h3 h4 h5 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encSpec (s a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (L a)) fun _ => rfl
  have v2 := vr (R := R) pf 2 (w := fun a => .nat (x a)) fun _ => rfl
  have v3 := vr (R := R) pf 3 (w := fun a => .nat (p a)) fun _ => rfl
  have v4 := vr (R := R) pf 4 (w := fun a => .nat (t a)) fun _ => rfl
  have k := mN (R := R) 1 pf
  have pk : Poly μ D (fun _ => 1) := Poly.const 1
  have vals := pValues (msucc (mmod v2 v1 hL)) (pDenseValues k v1 v3 pk)
    (pDenseValues k v1 v4 pk) (c := fun _ => []) (mnil pf)
  have g := pCheckerGuard v0 (pDenseControl k v1 v3 pk) (mdiv v2 v1 hL)
    (pDenseControl k v1 v4 pk)
  exact pExec vals g

theorem pSource {e1 e2 : E} {w : C → CompileArgs} {L : C → ℕ}
    (h1 : MB μ D R env e1 (fun a => encW (w a))) (h2 : MN μ D R env e2 L)
    (hk : SmallK μ D w) :
    MN μ D R env (c2 .sourceConfigs e1 e2) (fun a => sourceConfigs (w a, L a)) := by
  refine call2 .sourceConfigs h1 h2 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encW (w a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (L a)) fun _ => rfl
  exact mmul (pControlSize v0 hk) (mpow (msucc v1) (aRegs v0) (smallRegs hk))

theorem pPairConfigs {e1 e2 : E} {w : C → CompileArgs} {L : C → ℕ}
    (h1 : MB μ D R env e1 (fun a => encW (w a))) (h2 : MN μ D R env e2 L)
    (hk : SmallK μ D w) :
    MN μ D R env (c2 .pairConfigs e1 e2) (fun a => pairConfigs (w a, L a)) := by
  refine call2 .pairConfigs h1 h2 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encW (w a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (L a)) fun _ => rfl
  exact madd (pSource v0 v1 hk)
    (mmul (mN 2 pf) (mpow (msucc v1) (mN 1 pf) (Poly.const 1)))

theorem pairConfigs_pos (v : CompileArgs × ℕ) : 0 < pairConfigs v := by
  unfold pairConfigs
  have : 0 < (v.2 + 1) ^ 1 := Nat.pow_pos (by omega)
  omega

theorem pPairTr {e1 e2 e3 e4 e5 : E} {w : C → CompileArgs} {L x p t : C → ℕ}
    (h1 : MB μ D R env e1 (fun a => encW (w a))) (h2 : MN μ D R env e2 L)
    (h3 : MN μ D R env e3 x) (h4 : MN μ D R env e4 p) (h5 : MN μ D R env e5 t)
    (hk : SmallK μ D w) (hL : ∀ a, D a → 0 < L a) :
    MN μ D R env (c5 .pairTr e1 e2 e3 e4 e5)
      (fun a => pairTransition (w a, L a, x a, p a, t a)) := by
  refine call5 .pairTr h1 h2 h3 h4 h5 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encW (w a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (L a)) fun _ => rfl
  show MB μ D R _ pairTrBody _
  refine mlet (pSource v0 v1 hk) fun pf1 => ?_
  have s0 := vr (R := R) pf1 0 (w := fun a => .nat (sourceConfigs (w a, L a)))
    fun _ => rfl
  have u1 := vr (R := R) pf1 1 (w := fun a => encW (w a)) fun _ => rfl
  have u2 := vr (R := R) pf1 2 (w := fun a => .nat (L a)) fun _ => rfl
  have u3 := vr (R := R) pf1 3 (w := fun a => .nat (x a)) fun _ => rfl
  have u4 := vr (R := R) pf1 4 (w := fun a => .nat (p a)) fun _ => rfl
  have u5 := vr (R := R) pf1 5 (w := fun a => .nat (t a)) fun _ => rfl
  have en := pEnabled u1 u2 u3 u4 u5 hk hL
  have ch := pCheckerEnabled (aSpec u1) u2 u3 (msub u4 s0) (msub u5 s0) hL
  have lt4 := mlt u4 s0
  have lt5 := mlt u5 s0
  refine (mite lt4
    (res (mite lt5 (res en fun _ h => h.1) (res (mN 0 pf1) fun _ h => h.1))
      fun _ h => h.1)
    (res (mite lt5 (res (mN 0 pf1) fun _ h => h.1) (res ch fun _ h => h.1))
      fun _ h => h.1)).congr fun a _ => ?_
  simp only [pairTransition, apply_ite V.nat]

theorem pairTransition_le (v : EnabledArgs) : pairTransition v ≤ 1 := by
  unfold pairTransition
  dsimp only
  repeat' split
  all_goals omega

theorem squareTerm_le (v : SquareArgs × ℕ) : squareTerm v ≤ 1 := by
  unfold squareTerm
  exact (Nat.mul_le_mul (pairTransition_le _) (pairTransition_le _)).trans le_rfl

theorem pSquare {e1 e2 e3 e4 : E} {w : C → CompileArgs} {L i j : C → ℕ}
    (h1 : MB μ D R env e1 (fun a => encW (w a))) (h2 : MN μ D R env e2 L)
    (h3 : MN μ D R env e3 i) (h4 : MN μ D R env e4 j)
    (hk : SmallK μ D w) (hL : ∀ a, D a → 0 < L a) :
    MN μ D R env (c4 .squareEntry e1 e2 e3 e4)
      (fun a => squareEntry (w a, L a, i a, j a)) := by
  refine call4 .squareEntry h1 h2 h3 h4 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encW (w a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (L a)) fun _ => rfl
  show MB μ D R _ squareEntryBody _
  refine mlet (pPairConfigs v0 v1 hk) fun pf1 => ?_
  have u1 := vr (R := R) pf1 1 (w := fun a => encW (w a)) fun _ => rfl
  have u2 := vr (R := R) pf1 2 (w := fun a => .nat (L a)) fun _ => rfl
  set cnt : C → ℕ := fun a => alphabetSize (w a) * L a with hcnt
  have count := mmul (pAlphabetSize u1) u2
  set acc : C → ℕ → ℕ := fun a n =>
    MatrixEntry.foldSum (fun x => squareTerm ((w a, L a, i a, j a), x)) n 0 with hacc
  have asum : ∀ a n, acc a n =
      ∑ x ∈ Finset.range n, squareTerm ((w a, L a, i a, j a), x) := by
    intro a n
    simp only [hacc, MatrixEntry.foldSum_eq, Nat.zero_add]
  have ale : ∀ a n, acc a n ≤ n := by
    intro a n
    rw [asum]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun x _ => squareTerm_le _).trans ?_
    simp
  have pacc : Poly (Lμ μ) (LD D cnt) (fun q => V.size (.nat (acc q.1 q.2))) := by
    refine sizeNatP ((lp (SN.sizeP count) cnt).mono fun q hq => ?_)
    have h : q.2 < cnt q.1 := hq.2
    exact Nat.size_le_size ((ale _ _).trans h.le)
  refine (mfold cnt (fun a n => .nat (acc a n)) count
    ((mN 0 pf1).congr fun a _ => by simp [hacc, MatrixEntry.foldSum]) pacc
    fun fr => ?_).congr fun a _ => rfl
  set A : C → ℕ → V := fun a n => .nat (acc a n)
  have c0 := lc (R := R) fr
  have a1 := la (R := R) fr
  have M2 := lv (R := R) (acc := A)
    (w := fun a => .nat (pairConfigs (w a, L a))) fr 0 fun _ => rfl
  have w3 := lv (R := R) (acc := A) (w := fun a => encW (w a)) fr 1 fun _ => rfl
  have L4 := lv (R := R) (acc := A) (w := fun a => .nat (L a)) fr 2 fun _ => rfl
  have i5 := lv (R := R) (acc := A) (w := fun a => .nat (i a)) fr 3 fun _ => rfl
  have j6 := lv (R := R) (acc := A) (w := fun a => .nat (j a)) fr 4 fun _ => rfl
  have mpos : ∀ q : C × ℕ, LD D cnt q → 0 < pairConfigs (w q.1, L q.1) :=
    fun _ _ => pairConfigs_pos _
  have hk' : SmallK (Lμ μ) (LD D cnt) (fun q => w q.1) := lp hk cnt
  have hL' : ∀ q : C × ℕ, LD D cnt q → 0 < L q.1 := fun q h => hL _ h.1
  have P := pPairTr w3 L4 c0 (mdiv i5 M2 mpos) (mdiv j6 M2 mpos) hk' hL'
  have Q := pPairTr w3 L4 c0 (mmod i5 M2 mpos) (mmod j6 M2 mpos) hk' hL'
  refine (madd a1 (mmul P Q)).congr fun q _ => ?_
  have e : acc q.1 (q.2 + 1) =
      acc q.1 q.2 + squareTerm ((w q.1, L q.1, i q.1, j q.1), q.2) := by
    rw [asum, asum, Finset.sum_range_succ]
  simp only [A, e]
  rfl

/-! ### Boundary vectors -/

/-- Codes of the signed values `0`, `1`, `-1`. -/
def sc (z : ℤ) : ℕ := if z = 0 then 0 else if z = 1 then 1 else 2

def Signed (z : ℤ) : Prop := z = 0 ∨ z = 1 ∨ z = -1

theorem pFinalEntry {e1 e2 : E} {w : C → CompileArgs} {n : C → ℕ}
    (h1 : MB μ D R env e1 (fun a => encW (w a))) (h2 : MN μ D R env e2 n)
    (hk : SmallK μ D w) :
    MP μ D R env (c2 .finalEntry e1 e2)
      (fun a => CompactWire.finalEntry (w a, n a) = true) := by
  refine call2 .finalEntry h1 h2 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encW (w a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (n a)) fun _ => rfl
  have g := mgetD (enc := encB) (d := fun _ => false) (aFinals v0)
    (pStateControl (aK v0) (aS v0) v1 hk) (mN 0 pf)
  refine (mite (misZero v1) (res (mN 0 pf) fun _ h => h.1)
    (res g fun _ h => h.1)).congr fun a _ => ?_
  unfold CompactWire.finalEntry
  dsimp only
  by_cases h : n a = 0
  · simp [h]
  · simp only [h, if_false]
    cases (w a).2.2.2.1[CompactWire.stateControl
      ((w a).2.2.1.2.1, (w a).1.1, n a)]?.getD false <;> simp [encB, bnat]

theorem pConfigFinal {e1 e2 e3 : E} {w : C → CompileArgs} {L n : C → ℕ}
    (h1 : MB μ D R env e1 (fun a => encW (w a))) (h2 : MN μ D R env e2 L)
    (h3 : MN μ D R env e3 n) (hk : SmallK μ D w) :
    MP μ D R env (c3 .configFinal e1 e2 e3)
      (fun a => configurationFinal (w a, L a, n a) = true) := by
  refine call3 .configFinal h1 h2 h3 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encW (w a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (L a)) fun _ => rfl
  have v2 := vr (R := R) pf 2 (w := fun a => .nat (n a)) fun _ => rfl
  exact pFinalEntry v0 (pDenseControl (aRegs v0) v1 v2 (smallRegs hk)) hk

theorem signed_pairInitial (v : BoundaryArgs) : Signed (pairInitial v) := by
  unfold pairInitial Signed
  dsimp only
  repeat' split
  all_goals simp

theorem signed_pairFinal (v : BoundaryArgs) : Signed (pairFinal v) := by
  unfold pairFinal Signed
  dsimp only
  repeat' split
  all_goals simp

theorem pPairInit {e1 e2 e3 : E} {w : C → CompileArgs} {L n : C → ℕ}
    (h1 : MB μ D R env e1 (fun a => encW (w a))) (h2 : MN μ D R env e2 L)
    (h3 : MN μ D R env e3 n) (hk : SmallK μ D w) :
    MN μ D R env (c3 .pairInit e1 e2 e3) (fun a => sc (pairInitial (w a, L a, n a))) := by
  refine call3 .pairInit h1 h2 h3 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encW (w a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (L a)) fun _ => rfl
  show MB μ D R _ pairInitBody _
  refine mlet (pSource v0 v1 hk) fun pf1 => ?_
  have s0 := vr (R := R) pf1 0 (w := fun a => .nat (sourceConfigs (w a, L a)))
    fun _ => rfl
  have u3 := vr (R := R) pf1 3 (w := fun a => .nat (n a)) fun _ => rfl
  refine (mite (mlt u3 s0) (res (misZero u3) fun _ h => h.1)
    (res (misZero (msub u3 s0)) fun _ h => h.1)).congr fun a _ => ?_
  unfold pairInitial CompactWire.initialEntry sc
  dsimp only
  by_cases h : n a < sourceConfigs (w a, L a)
  · by_cases z : n a = 0
    · simp [h, z]
    · simp [h, z]
  · by_cases z : n a - sourceConfigs (w a, L a) = 0
    · simp [h, z]
    · simp [h, z]

theorem pPairFin {e1 e2 e3 : E} {w : C → CompileArgs} {L n : C → ℕ}
    (h1 : MB μ D R env e1 (fun a => encW (w a))) (h2 : MN μ D R env e2 L)
    (h3 : MN μ D R env e3 n) (hk : SmallK μ D w) :
    MN μ D R env (c3 .pairFin e1 e2 e3) (fun a => sc (pairFinal (w a, L a, n a))) := by
  refine call3 .pairFin h1 h2 h3 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encW (w a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (L a)) fun _ => rfl
  show MB μ D R _ pairFinBody _
  refine mlet (pSource v0 v1 hk) fun pf1 => ?_
  have s0 := vr (R := R) pf1 0 (w := fun a => .nat (sourceConfigs (w a, L a)))
    fun _ => rfl
  have u1 := vr (R := R) pf1 1 (w := fun a => encW (w a)) fun _ => rfl
  have u2 := vr (R := R) pf1 2 (w := fun a => .nat (L a)) fun _ => rfl
  have u3 := vr (R := R) pf1 3 (w := fun a => .nat (n a)) fun _ => rfl
  have cf := pConfigFinal u1 u2 u3 hk
  have dc := pDenseControl (mN (R := R) 1 pf1) u2 (msub u3 s0) (Poly.const 1)
  refine (mite (mlt u3 s0) (res cf fun _ h => h.1)
    (res (mite (meq dc (mN 1 pf1)) (res (mN 2 pf1) fun _ h => h.1)
      (res (mN 0 pf1) fun _ h => h.1)) fun _ h => h.1)).congr fun a _ => ?_
  unfold pairFinal sc
  dsimp only
  by_cases h : n a < sourceConfigs (w a, L a)
  · by_cases c : configurationFinal (w a, L a, n a) = true <;> simp [h, c]
  · by_cases z : denseControl (1, L a, n a - sourceConfigs (w a, L a)) = 1
    · simp [h, z]
    · simp [h, z]

theorem pSignedProd {e1 e2 : E} {x y : C → ℤ}
    (h1 : MN μ D R env e1 (fun a => sc (x a)))
    (h2 : MN μ D R env e2 (fun a => sc (y a)))
    (hx : ∀ a, D a → Signed (x a)) (hy : ∀ a, D a → Signed (y a)) :
    MN μ D R env (c2 .signedProd e1 e2) (fun a => sc (signedProduct (x a) (y a))) := by
  refine call2 .signedProd h1 h2 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => .nat (sc (x a))) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (sc (y a))) fun _ => rfl
  refine (mite (misZero v0) (res (mN 0 pf) fun _ h => h.1)
    (res (mite (misZero v1) (res (mN 0 pf) fun _ h => h.1)
      (res (mite (meq v0 v1) (res (mN 1 pf) fun _ h => h.1)
        (res (mN 2 pf) fun _ h => h.1)) fun _ h => h.1)) fun _ h => h.1)).congr
    fun a ha => ?_
  rcases hx a ha with e | e | e <;> rcases hy a ha with f | f | f <;>
    simp [e, f, sc, signedProduct]

theorem signed_product {x y : ℤ} : Signed (signedProduct x y) := by
  unfold signedProduct Signed
  repeat' split
  all_goals simp

theorem pSqInit {e1 e2 e3 : E} {w : C → CompileArgs} {L n : C → ℕ}
    (h1 : MB μ D R env e1 (fun a => encW (w a))) (h2 : MN μ D R env e2 L)
    (h3 : MN μ D R env e3 n) (hk : SmallK μ D w) :
    MN μ D R env (c3 .sqInit e1 e2 e3)
      (fun a => sc (squareInitial (w a, L a, n a))) := by
  refine call3 .sqInit h1 h2 h3 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encW (w a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (L a)) fun _ => rfl
  show MB μ D R _ (sqBody .pairInit) _
  refine mlet (pPairConfigs v0 v1 hk) fun pf1 => ?_
  have m0 := vr (R := R) pf1 0 (w := fun a => .nat (pairConfigs (w a, L a)))
    fun _ => rfl
  have u1 := vr (R := R) pf1 1 (w := fun a => encW (w a)) fun _ => rfl
  have u2 := vr (R := R) pf1 2 (w := fun a => .nat (L a)) fun _ => rfl
  have u3 := vr (R := R) pf1 3 (w := fun a => .nat (n a)) fun _ => rfl
  have mpos : ∀ a, D a → 0 < pairConfigs (w a, L a) := fun _ _ => pairConfigs_pos _
  have A := pPairInit u1 u2 (mdiv u3 m0 mpos) hk
  have B := pPairInit u1 u2 (mmod u3 m0 mpos) hk
  exact pSignedProd A B (fun _ _ => signed_pairInitial _)
    (fun _ _ => signed_pairInitial _)

theorem pSqFin {e1 e2 e3 : E} {w : C → CompileArgs} {L n : C → ℕ}
    (h1 : MB μ D R env e1 (fun a => encW (w a))) (h2 : MN μ D R env e2 L)
    (h3 : MN μ D R env e3 n) (hk : SmallK μ D w) :
    MN μ D R env (c3 .sqFin e1 e2 e3)
      (fun a => sc (squareFinal (w a, L a, n a))) := by
  refine call3 .sqFin h1 h2 h3 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encW (w a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (L a)) fun _ => rfl
  show MB μ D R _ (sqBody .pairFin) _
  refine mlet (pPairConfigs v0 v1 hk) fun pf1 => ?_
  have m0 := vr (R := R) pf1 0 (w := fun a => .nat (pairConfigs (w a, L a)))
    fun _ => rfl
  have u1 := vr (R := R) pf1 1 (w := fun a => encW (w a)) fun _ => rfl
  have u2 := vr (R := R) pf1 2 (w := fun a => .nat (L a)) fun _ => rfl
  have u3 := vr (R := R) pf1 3 (w := fun a => .nat (n a)) fun _ => rfl
  have mpos : ∀ a, D a → 0 < pairConfigs (w a, L a) := fun _ _ => pairConfigs_pos _
  have A := pPairFin u1 u2 (mdiv u3 m0 mpos) hk
  have B := pPairFin u1 u2 (mmod u3 m0 mpos) hk
  exact pSignedProd A B (fun _ _ => signed_pairFinal _)
    (fun _ _ => signed_pairFinal _)

theorem pSignedRes {e1 e2 : E} {z : C → ℤ} {m : C → ℕ}
    (h1 : MN μ D R env e1 (fun a => sc (z a))) (h2 : MN μ D R env e2 m)
    (hz : ∀ a, D a → Signed (z a)) (hm : ∀ a, D a → 0 < m a) :
    MN μ D R env (c2 .signedRes e1 e2) (fun a => signedResidue (z a) (m a)) := by
  refine call2 .signedRes h1 h2 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => .nat (sc (z a))) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (m a)) fun _ => rfl
  refine (mite (misZero v0) (res (mN 0 pf) fun _ h => h.1)
    (res (mite (meq v0 (mN 1 pf))
      (res (mmod (mN 1 pf) v1 hm) fun _ h => h.1)
      (res (mmod (mpred v1) v1 hm) fun _ h => h.1)) fun _ h => h.1)).congr
    fun a ha => ?_
  rcases hz a ha with e | e | e <;> simp [e, sc, signedResidue]

theorem pInitRes {e1 e2 e3 e4 : E} {w : C → CompileArgs} {L i m : C → ℕ}
    (h1 : MB μ D R env e1 (fun a => encW (w a))) (h2 : MN μ D R env e2 L)
    (h3 : MN μ D R env e3 i) (h4 : MN μ D R env e4 m) (hk : SmallK μ D w)
    (hm : ∀ a, D a → 0 < m a) :
    MN μ D R env (c4 .initRes e1 e2 e3 e4)
      (fun a => initialResidue (w a, L a, i a) (m a)) := by
  refine call4 .initRes h1 h2 h3 h4 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encW (w a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (L a)) fun _ => rfl
  have v2 := vr (R := R) pf 2 (w := fun a => .nat (i a)) fun _ => rfl
  have v3 := vr (R := R) pf 3 (w := fun a => .nat (m a)) fun _ => rfl
  exact pSignedRes (pSqInit v0 v1 v2 hk) v3 (fun _ _ => signed_product) hm

theorem pFinRes {e1 e2 e3 e4 : E} {w : C → CompileArgs} {L i m : C → ℕ}
    (h1 : MB μ D R env e1 (fun a => encW (w a))) (h2 : MN μ D R env e2 L)
    (h3 : MN μ D R env e3 i) (h4 : MN μ D R env e4 m) (hk : SmallK μ D w)
    (hm : ∀ a, D a → 0 < m a) :
    MN μ D R env (c4 .finRes e1 e2 e3 e4)
      (fun a => finalResidue (w a, L a, i a) (m a)) := by
  refine call4 .finRes h1 h2 h3 h4 rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => encW (w a)) fun _ => rfl
  have v1 := vr (R := R) pf 1 (w := fun a => .nat (L a)) fun _ => rfl
  have v2 := vr (R := R) pf 2 (w := fun a => .nat (i a)) fun _ => rfl
  have v3 := vr (R := R) pf 3 (w := fun a => .nat (m a)) fun _ => rfl
  exact pSignedRes (pSqFin v0 v1 v2 hk) v3 (fun _ _ => signed_product) hm

end RegisterAutomata.PSpace.Mem
