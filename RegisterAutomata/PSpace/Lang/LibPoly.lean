import RegisterAutomata.PSpace.Lang.LibArith

/-!
Polynomial evaluation by Horner's rule as a straight-line AL expression, and the
length of a list as a recursive AL function.
-/

namespace RegisterAutomata.PSpace.Lang.Lib

open RegisterAutomata.PSpace
open RegisterAutomata.PSpace.Lang.Examples

variable {F : Type} [Fintype F] [DecidableEq F] {P : Program F}

/-! ### Horner's rule -/

def horner : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, n => c + horner cs n * n

/-- An expression computing `horner cs env[x]`. -/
def hornerE {F : Type} (x : ℕ) : List ℕ → Expr F
  | [] => .lit (.nat 0)
  | c :: cs =>
      .letE (hornerE x cs)
        (.letE (mulE 0 (x + 1))
          (.letE (.lit (.nat c)) (addE 0 1)))

/-- A bound on every number that occurs while evaluating `horner cs n`. -/
def hornerBound (cs : List ℕ) (n : ℕ) : ℕ := cs.sum * (n + 1) ^ cs.length

theorem horner_le_bound (cs : List ℕ) (n : ℕ) : horner cs n ≤ hornerBound cs n := by
  induction cs with
  | nil => simp [horner, hornerBound]
  | cons c cs ih =>
      have h1 : horner cs n * n ≤ cs.sum * (n + 1) ^ cs.length * (n + 1) :=
        Nat.mul_le_mul ih (by omega)
      have h2 : c ≤ c * (n + 1) ^ (cs.length + 1) :=
        Nat.le_mul_of_pos_right c (Nat.pow_pos (by omega))
      have e : hornerBound (c :: cs) n =
          c * (n + 1) ^ (cs.length + 1) +
            cs.sum * (n + 1) ^ cs.length * (n + 1) := by
        simp only [hornerBound, List.sum_cons, List.length_cons, pow_succ]
        ring
      rw [e]
      exact Nat.add_le_add h2 h1

theorem hornerBound_mono (c : ℕ) (cs : List ℕ) (n : ℕ) :
    hornerBound cs n ≤ hornerBound (c :: cs) n := by
  unfold hornerBound
  refine Nat.mul_le_mul ?_ ?_
  · simp
  · exact Nat.pow_le_pow_right (by omega) (by simp)

theorem horner_mul_le_bound (c : ℕ) (cs : List ℕ) (n : ℕ) :
    horner cs n * n ≤ hornerBound (c :: cs) n := by
  have := horner_le_bound (c :: cs) n
  simp only [horner] at this
  omega

theorem coeff_le_bound (c : ℕ) (cs : List ℕ) (n : ℕ) :
    c ≤ hornerBound (c :: cs) n := by
  have := horner_le_bound (c :: cs) n
  simp only [horner] at this
  omega

def hornerTime (len n B : ℕ) : ℕ := len * ((n + 1) * (3 * B + 8) + 20) + 1

def hornerSpace (f s : ℕ) : ℕ := 6 * f + 30 * s + 100

theorem horner_evalB {env : List V} {x n s : ℕ}
    (hx : env[x]? = some (.nat n)) (hn : n.size ≤ s) (cs : List ℕ)
    (B : ℕ) (hB : hornerBound cs n ≤ B) (hs : B.size ≤ s) :
    EvalB P env (hornerE x cs) (.nat (horner cs n))
      (hornerTime cs.length n B) (hornerSpace (frameSize env) s) := by
  set f := frameSize env with hf
  have hS : hornerSpace f s = 6 * f + 30 * s + 100 := rfl
  have h0 : (0 : ℕ).size = 0 := by simp
  induction cs with
  | nil =>
      rw [hS]
      exact EvalB.lit (v := .nat 0) (by simp [hornerTime]) (by omega)
        (by rw [sizeNat, h0]; omega)
  | cons c cs ih =>
      have hB' : hornerBound cs n ≤ B := le_trans (hornerBound_mono c cs n) hB
      have hH : horner cs n ≤ B := le_trans (horner_le_bound cs n) hB'
      have hM : horner cs n * n ≤ B := le_trans (horner_mul_le_bound c cs n) hB
      have hc : c ≤ B := le_trans (coeff_le_bound c cs n) hB
      have hsum : c + horner cs n * n ≤ B := by
        have := le_trans (horner_le_bound (c :: cs) n) hB
        simpa [horner] using this
      set H := horner cs n with hHdef
      have sH : H.size ≤ s := le_trans (Nat.size_le_size hH) hs
      have sM : (H * n).size ≤ s := le_trans (Nat.size_le_size hM) hs
      have sc : c.size ≤ s := le_trans (Nat.size_le_size hc) hs
      have ssum : (c + H * n).size ≤ s := le_trans (Nat.size_le_size hsum) hs
      have hrec := ih hB'
      set env1 : List V := .nat H :: env with henv1
      set env2 : List V := .nat (H * n) :: env1 with henv2
      set env3 : List V := .nat c :: env2 with henv3
      have f1 : frameSize env1 ≤ f + s + 2 := by
        rw [henv1, frameSize_cons1, ← hf, sizeNat]
        omega
      have f2 : frameSize env2 ≤ f + 2 * s + 4 := by
        rw [henv2, frameSize_cons1, sizeNat]
        omega
      have f3 : frameSize env3 ≤ f + 3 * s + 6 := by
        rw [henv3, frameSize_cons1, sizeNat]
        omega
      have hadd : EvalB P env3 (addE 0 1) (.nat (c + H * n)) (3 * (H * n) + 3)
          (2 * f + 14 * s + 40) := by
        have h := add_evalB (P := P) (env := env3) (x := 0) (y := 1) (a := c)
          (b := H * n) rfl rfl
        refine h.mono le_rfl ?_
        unfold addSpace
        omega
      have hlit : EvalB P env2 (.lit (.nat c)) (.nat c) 1 (f + 3 * s + 10) :=
        EvalB.lit le_rfl (by omega) (by rw [sizeNat]; omega)
      have hinner : EvalB P env2 (.letE (.lit (.nat c)) (addE 0 1))
          (.nat (c + H * n)) (1 + (3 * (H * n) + 3) + 1) (3 * f + 18 * s + 50) :=
        EvalB.letE hlit hadd (by omega) (by simp only [savedFrameSize]; omega)
      have hmul : EvalB P env1 (mulE 0 (x + 1)) (.nat (H * n))
          (n * (3 * (H * n) + 4) + 3) (4 * f + 22 * s + 70) := by
        have h := mul_evalB (P := P) (env := env1) (x := 0) (y := x + 1) (a := H)
          (b := n) (s := s) rfl (by simpa [henv1] using hx) sH hn sM
        refine h.mono le_rfl ?_
        unfold mulSpace
        omega
      have hmid : EvalB P env1
          (.letE (mulE 0 (x + 1)) (.letE (.lit (.nat c)) (addE 0 1)))
          (.nat (c + H * n))
          (n * (3 * (H * n) + 4) + 3 + (1 + (3 * (H * n) + 3) + 1) + 1)
          (5 * f + 24 * s + 80) :=
        EvalB.letE hmul hinner (by omega) (by simp only [savedFrameSize]; omega)
      have hrec' : EvalB P env (hornerE x cs) (.nat H) (hornerTime cs.length n B)
          (6 * f + 30 * s + 100) := hS ▸ hrec
      have hall := EvalB.letE (S := 6 * f + 30 * s + 100) hrec' hmid le_rfl
        (by simp only [savedFrameSize, ← hf]; omega)
      rw [hS]
      refine hall.mono ?_ le_rfl
      have t1 : n * (3 * (H * n) + 4) ≤ n * (3 * B + 4) :=
        Nat.mul_le_mul_left _ (by omega)
      have t2 : (n + 1) * (3 * B + 8) = n * (3 * B + 4) + 4 * n + 3 * B + 8 := by
        ring
      have t3 : hornerTime (c :: cs).length n B =
          hornerTime cs.length n B + ((n + 1) * (3 * B + 8) + 20) := by
        simp only [hornerTime, List.length_cons, Nat.succ_mul]
        generalize cs.length * ((n + 1) * (3 * B + 8) + 20) = A
        omega
      rw [t3, t2]
      generalize n * (3 * (H * n) + 4) = A1 at t1 ⊢
      generalize n * (3 * B + 4) = A2 at t1 ⊢
      omega

/-! ### Every polynomial is a Horner form -/

def addCoeffs : List ℕ → List ℕ → List ℕ
  | [], ds => ds
  | cs, [] => cs
  | c :: cs, d :: ds => (c + d) :: addCoeffs cs ds

theorem horner_addCoeffs (cs ds : List ℕ) (n : ℕ) :
    horner (addCoeffs cs ds) n = horner cs n + horner ds n := by
  induction cs generalizing ds with
  | nil => simp [addCoeffs, horner]
  | cons c cs ih =>
      cases ds with
      | nil => simp [addCoeffs, horner]
      | cons d ds =>
          simp only [addCoeffs, horner, ih]
          ring

theorem horner_monomial (k c n : ℕ) :
    horner (List.replicate k 0 ++ [c]) n = c * n ^ k := by
  induction k with
  | zero => simp [horner]
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, horner, ih, pow_succ]
      ring

theorem exists_horner (p : Polynomial ℕ) :
    ∃ cs : List ℕ, ∀ n, horner cs n = p.eval n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨cs, hcs⟩ := hp
      obtain ⟨ds, hds⟩ := hq
      refine ⟨addCoeffs cs ds, fun n => ?_⟩
      rw [horner_addCoeffs, hcs, hds, Polynomial.eval_add]
  | monomial k c =>
      refine ⟨List.replicate k 0 ++ [c], fun n => ?_⟩
      rw [horner_monomial, Polynomial.eval_monomial]

/-! ### Length of a list -/

/-- `length l`, as the body of the function `r`. -/
def lengthBody {F : Type} (r : F) : Expr F :=
  .ite (.op .isNil [.var 0]) (.lit (.nat 0))
    (.op .succ [.call r [.op .tail [.var 0]]])

def lengthSpace (k V : ℕ) : ℕ := k * (V + 20) + 4 * V + 3 * k + 40

theorem length_evalB {F : Type} [Fintype F] [DecidableEq F] {P : Program F}
    (r : F) (hbody : P.body r = lengthBody r) (ha : P.arity r = 1)
    (vs : List V) (W : ℕ) (hW : valuesSize vs ≤ W) :
    EvalB P [.list vs] (lengthBody r) (.nat vs.length)
      (10 * (vs.length + 1)) (lengthSpace vs.length W) := by
  induction vs with
  | nil =>
      have hf : frameSize [.list []] = 3 := by
        simp [frameSize, sizeCons, sizeList, sizeNil]
      have h0 : (0 : ℕ).size = 0 := by simp
      have hs : lengthSpace 0 W = 4 * W + 40 := by
        unfold lengthSpace
        omega
      rw [List.length_nil, hs]
      have hc : EvalB P [.list []] (.op .isNil [.var 0]) (.nat 1) 2 (4 * W + 40) :=
        EvalB.op1var (v := .list []) rfl (by simp [evalOp]) le_rfl
          (by rw [hf, sizeList, sizeOne, sizeNil]; omega)
      have hz : EvalB P [.list []] (.lit (.nat 0)) (.nat 0) 1 (4 * W + 40) :=
        EvalB.lit le_rfl (by omega) (by rw [sizeNat, h0]; omega)
      exact (EvalB.iteTrue hc hz).mono (by omega) le_rfl
  | cons v vs ih =>
      have hW' : valuesSize vs ≤ W := by
        rw [sizeCons] at hW
        omega
      have hrec := ih hW'
      rw [sizeCons] at hW
      have hlen : vs.length.size ≤ vs.length := by
        rw [Nat.size_le]
        exact Nat.lt_two_pow_self
      have hlen1 : (vs.length + 1).size ≤ vs.length + 1 := by
        rw [Nat.size_le]
        exact Nat.lt_two_pow_self
      set k := vs.length with hk
      have hstep : lengthSpace (k + 1) W = lengthSpace k W + (W + 23) := by
        unfold lengthSpace
        rw [Nat.succ_mul]
        omega
      have hge : 4 * W + 3 * k + 40 ≤ lengthSpace k W := by
        unfold lengthSpace
        omega
      rw [List.length_cons, ← hk]
      set S := lengthSpace (k + 1) W with hS
      have hf : frameSize [.list (v :: vs)] ≤ W + 3 := by
        simp only [frameSize, List.length_cons, List.length_nil, sizeCons,
          sizeList, sizeNil]
        omega
      have hc : EvalB P [.list (v :: vs)] (.op .isNil [.var 0]) (.nat 0) 2 S :=
        EvalB.op1var (v := .list (v :: vs)) rfl (by simp [evalOp]) le_rfl
          (by rw [sizeList, sizeZero, sizeCons]; omega)
      have htl : EvalB P [.list (v :: vs)] (.op .tail [.var 0]) (.list vs) 2 S :=
        EvalB.op1var (v := .list (v :: vs)) rfl (by simp [evalOp]) le_rfl
          (by rw [sizeList, sizeList, sizeCons]; omega)
      have hargs := ListB.one htl (by rw [sizeList]; omega)
      have hcall : EvalB P [.list (v :: vs)] (.call r [.op .tail [.var 0]])
          (.nat k) (2 + 10 * (k + 1) + 1) S :=
        EvalB.call (f := r) hargs (by simp [ha]) (by rw [hbody]; exact hrec)
          le_rfl (by simp only [savedFrameSize]; omega)
      have hsucc : EvalB P [.list (v :: vs)]
          (.op .succ [.call r [.op .tail [.var 0]]]) (.nat (k + 1))
          (2 + 10 * (k + 1) + 1 + 1) S :=
        op1 hcall (by simp [evalOp]) (by rw [sizeNat, sizeNat]; omega)
      exact (EvalB.iteFalse hc hsucc).mono (by omega) le_rfl

end RegisterAutomata.PSpace.Lang.Lib
