import RegisterAutomata.PSpace.Lang.LibBinary

/-!
Verified AL arithmetic: multiplication, powers, truncated subtraction, division
with remainder, polynomial evaluation and list length.
-/

namespace RegisterAutomata.PSpace.Lang.Lib

open RegisterAutomata.PSpace
open RegisterAutomata.PSpace.Lang.Examples

variable {F : Type} [Fintype F] [DecidableEq F] {P : Program F}

/-! ### Multiplication -/

/-- `env[x] * env[y]`. -/
def mulE {F : Type} (x y : ℕ) : Expr F :=
  .fold (.var y) (.lit (.nat 0)) (addE (x + 2) 1)

def mulSpace (f s : ℕ) : ℕ := 3 * f + 16 * s + 40

theorem mul_evalB {env : List V} {x y a b s : ℕ}
    (hx : env[x]? = some (.nat a)) (hy : env[y]? = some (.nat b))
    (ha : a.size ≤ s) (hb : b.size ≤ s) (hab : (a * b).size ≤ s) :
    EvalB P env (mulE x y) (.nat (a * b)) (b * (3 * (a * b) + 4) + 3)
      (mulSpace (frameSize env) s) := by
  set f := frameSize env with hf
  have hS : mulSpace f s = 3 * f + 16 * s + 40 := rfl
  rw [hS]
  have hacc : ∀ i, i ≤ b → (i * a).size ≤ s := by
    intro i hi
    refine le_trans (Nat.size_le_size ?_) hab
    rw [Nat.mul_comm a b]
    exact Nat.mul_le_mul_right _ hi
  have hfold : FoldB P env (addE (x + 2) 1) 0 b (.nat (0 * a)) (.nat (b * a))
      (b * (3 * (a * b) + 3 + 1)) (3 * f + 16 * s + 40) := by
    refine FoldB.of_steps (fun i => .nat (i * a)) b (3 * (a * b) + 3)
      (2 * f + 12 * s + 28) (s + 1) (s + 1) _ ?_ ?_ (by omega) (by omega)
    · intro i hi
      have s1 := hacc i (by omega)
      have s2 := hacc (i + 1) (by omega)
      have si : i.size ≤ s := le_trans (Nat.size_le_size (by omega)) hb
      have h0 : (.nat i :: .nat (i * a) :: env : List V)[x + 2]? =
          some (.nat a) := by simpa using hx
      have h1 : (.nat i :: .nat (i * a) :: env : List V)[1]? =
          some (.nat (i * a)) := rfl
      have h := add_evalB (P := P) h0 h1
      have e : a + i * a = (i + 1) * a := by ring
      rw [e] at h
      refine h.mono ?_ ?_
      · have : i * a ≤ a * b := by
          rw [Nat.mul_comm a b]
          exact Nat.mul_le_mul_right _ (by omega)
        omega
      · unfold addSpace
        rw [frameSize_cons2, ← hf, e]
        simp only [sizeNat]
        omega
    · intro i hi
      have := hacc i hi
      rw [sizeNat]
      omega
  rw [Nat.zero_mul, Nat.mul_comm b a] at hfold
  have h0 : (0 : ℕ).size = 0 := by simp
  have hc : EvalB P env (.var y) (.nat b) 1 (3 * f + 16 * s + 40) :=
    EvalB.var hy le_rfl (by omega) (by rw [sizeNat]; omega)
  have hi : EvalB P env (.lit (.nat 0)) (.nat 0) 1 (f + 1) :=
    EvalB.lit le_rfl (by omega) (by rw [sizeNat, h0]; omega)
  refine (EvalB.fold hc hi hfold (by rw [sizeNat]; omega)).mono ?_ le_rfl
  have : b * (3 * (a * b) + 3 + 1) = b * (3 * (a * b) + 4) := by ring
  omega

/-! ### Truncated subtraction -/

/-- `env[x] - env[y]`. -/
def subE {F : Type} (x y : ℕ) : Expr F :=
  .fold (.var y) (.var x) (.op .pred [.var 1])

def subSpace (f s : ℕ) : ℕ := 2 * f + 8 * s + 20

theorem sub_evalB {env : List V} {x y a b s : ℕ}
    (hx : env[x]? = some (.nat a)) (hy : env[y]? = some (.nat b))
    (ha : a.size ≤ s) (hb : b.size ≤ s) :
    EvalB P env (subE x y) (.nat (a - b)) (3 * b + 3)
      (subSpace (frameSize env) s) := by
  set f := frameSize env with hf
  have hS : subSpace f s = 2 * f + 8 * s + 20 := rfl
  rw [hS]
  have hacc : ∀ i, (a - i).size ≤ s := fun i =>
    le_trans (Nat.size_le_size (Nat.sub_le a i)) ha
  have hfold : FoldB P env (.op .pred [.var 1]) 0 b (.nat (a - 0)) (.nat (a - b))
      (b * (2 + 1)) (2 * f + 8 * s + 20) := by
    refine FoldB.of_steps (fun i => .nat (a - i)) b 2 (f + 4 * s + 6) (s + 1)
      (s + 1) _ ?_ ?_ (by omega) (by omega)
    · intro i hi
      have si : i.size ≤ s := le_trans (Nat.size_le_size (by omega)) hb
      have s1 := hacc i
      have s2 := hacc (i + 1)
      have hv : a - i - 1 = a - (i + 1) := by omega
      refine EvalB.op1var (v := .nat (a - i)) rfl
        (by simp [evalOp, hv]) le_rfl ?_
      show frameSize (.nat i :: .nat (a - i) :: env) + _ + _ ≤ _
      rw [frameSize_cons2, ← hf]
      simp only [sizeNat]
      omega
    · intro i _
      have := hacc i
      rw [sizeNat]
      omega
  rw [Nat.sub_zero] at hfold
  have hc : EvalB P env (.var y) (.nat b) 1 (2 * f + 8 * s + 20) :=
    EvalB.var hy le_rfl (by omega) (by rw [sizeNat]; omega)
  have hi : EvalB P env (.var x) (.nat a) 1 (f + s + 1) :=
    EvalB.var hx le_rfl (by omega) (by rw [sizeNat]; omega)
  exact (EvalB.fold hc hi hfold (by rw [sizeNat]; omega)).mono (by omega) le_rfl

/-! ### Division with remainder -/

def divStepE {F : Type} (y : ℕ) : Expr F :=
  .letE (.op .succ [.op .head [.op .tail [.var 1]]])
    (.ite (.op .isZero [subE (y + 3) 0])
      (.op .cons [.op .succ [.op .head [.var 2]], .lit (.list [.nat 0])])
      (.op .cons [.op .head [.var 2], .op .cons [.var 0, .op .nil []]]))

/-- `[env[x] / env[y], env[x] % env[y]]` for a positive divisor. -/
def divModE {F : Type} (x y : ℕ) : Expr F :=
  .fold (.var x) (.lit (.list [.nat 0, .nat 0])) (divStepE y)

def qrV (n b : ℕ) : V := .list [.nat (n / b), .nat (n % b)]

def divSpace (f s : ℕ) : ℕ := 6 * f + 60 * s + 300

theorem qr_step_wrap (k b : ℕ) (hb : 0 < b) (h : k % b + 1 = b) :
    (k + 1) / b = k / b + 1 ∧ (k + 1) % b = 0 := by
  rw [Nat.div_mod_unique hb]
  refine ⟨?_, hb⟩
  have := Nat.mod_add_div k b
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem qr_step_keep (k b : ℕ) (hb : 0 < b) (h : k % b + 1 ≠ b) :
    (k + 1) / b = k / b ∧ (k + 1) % b = k % b + 1 := by
  rw [Nat.div_mod_unique hb]
  have h1 := Nat.mod_lt k hb
  have := Nat.mod_add_div k b
  omega

theorem qrV_size (i b s : ℕ) (hi : i.size ≤ s) : V.size (qrV i b) ≤ 2 * s + 6 := by
  have h1 : (i / b).size ≤ s := le_trans (Nat.size_le_size (Nat.div_le_self i b)) hi
  have h2 : (i % b).size ≤ s := le_trans (Nat.size_le_size (Nat.mod_le i b)) hi
  simp only [qrV, sizeList, sizeCons, sizeNil, sizeNat]
  omega

theorem divStep_evalB {env : List V} {y b k s : ℕ}
    (hy : env[y]? = some (.nat b)) (hb : 0 < b) (hbs : b.size ≤ s)
    (hk : k.size ≤ s) (hk1 : (k + 1).size ≤ s) :
    EvalB P (.nat k :: qrV k b :: env) (divStepE y) (qrV (k + 1) b)
      (3 * b + 30) (5 * frameSize env + 44 * s + 220) := by
  set f := frameSize env with hf
  set env' : List V := .nat k :: qrV k b :: env with henv'
  have hq := qrV_size k b s hk
  have hf' : frameSize env' ≤ f + 3 * s + 9 := by
    rw [henv', frameSize_cons2, ← hf, sizeNat]
    omega
  have hdiv : (k / b).size ≤ s :=
    le_trans (Nat.size_le_size (Nat.div_le_self k b)) hk
  have hdiv1 : (k / b + 1).size ≤ s := by
    refine le_trans (Nat.size_le_size ?_) hk1
    have := Nat.div_le_self k b
    omega
  have hmod : (k % b).size ≤ s :=
    le_trans (Nat.size_le_size (Nat.mod_le k b)) hk
  have hmod1 : (k % b + 1).size ≤ s := by
    refine le_trans (Nat.size_le_size ?_) hk1
    have := Nat.mod_le k b
    omega
  set r : ℕ := k % b + 1 with hr
  set env'' : List V := .nat r :: env' with henv''
  have hf'' : frameSize env'' ≤ f + 4 * s + 11 := by
    rw [henv'', frameSize_cons1, sizeNat]
    omega
  have hacc : env'[1]? = some (qrV k b) := rfl
  have htl : EvalB P env' (.op .tail [.var 1]) (.list [.nat (k % b)]) 2
      (f + 8 * s + 40) :=
    EvalB.op1var hacc (by simp [qrV, evalOp]) le_rfl
      (by simp only [sizeList, sizeCons, sizeNil, sizeNat]; omega)
  have hhd : EvalB P env' (.op .head [.op .tail [.var 1]]) (.nat (k % b)) 3
      (f + 8 * s + 40) :=
    op1 htl (by simp [evalOp])
      (by simp only [sizeList, sizeCons, sizeNil, sizeNat]; omega)
  have hsucc : EvalB P env' (.op .succ [.op .head [.op .tail [.var 1]]])
      (.nat r) 4 (f + 8 * s + 40) :=
    op1 hhd (by simp [evalOp, hr]) (by simp only [sizeNat]; omega)
  set S2 := 4 * f + 36 * s + 190 with hS2
  have hacc2 : env''[2]? = some (qrV k b) := rfl
  have hr0 : env''[0]? = some (.nat r) := rfl
  have hy3 : env''[y + 3]? = some (.nat b) := by simpa [henv'', henv'] using hy
  have hrle : r ≤ b := by
    have := Nat.mod_lt k hb
    omega
  have hsub : EvalB P env'' (subE (y + 3) 0) (.nat (b - r)) (3 * r + 3) S2 := by
    refine (sub_evalB (P := P) (s := s) hy3 hr0 hbs hmod1).mono le_rfl ?_
    unfold subSpace
    omega
  have hbr : (b - r).size ≤ s := le_trans (Nat.size_le_size (Nat.sub_le b r)) hbs
  have hz : EvalB P env'' (.op .isZero [subE (y + 3) 0])
      (.nat (if b - r = 0 then 1 else 0)) (3 * r + 3 + 1) S2 := by
    have hsz : V.size (.nat (if b - r = 0 then 1 else 0)) ≤ 2 := by
      split <;> simp [V.size]
    refine op1 hsub (by simp [evalOp]) ?_
    rw [sizeNat]
    omega
  have hhq : EvalB P env'' (.op .head [.var 2]) (.nat (k / b)) 2 S2 :=
    EvalB.op1var hacc2 (by simp [qrV, evalOp]) le_rfl
      (by simp only [sizeNat]; omega)
  have h0 : (0 : ℕ).size = 0 := by simp
  have hfinal : ∀ v, EvalB P env'' (.ite (.op .isZero [subE (y + 3) 0])
        (.op .cons [.op .succ [.op .head [.var 2]], .lit (.list [.nat 0])])
        (.op .cons [.op .head [.var 2], .op .cons [.var 0, .op .nil []]]))
        v (3 * b + 20) S2 →
      EvalB P env' (divStepE y) v (3 * b + 30) (5 * f + 44 * s + 220) := by
    intro v hv
    have := EvalB.letE (S := 5 * f + 44 * s + 220) hsucc hv (by omega)
      (by simp only [savedFrameSize]; omega)
    exact this.mono (by omega) le_rfl
  apply hfinal
  by_cases hw : r = b
  · have hz1 : EvalB P env'' (.op .isZero [subE (y + 3) 0]) (.nat 1)
        (3 * r + 3 + 1) S2 := by
      have : b - r = 0 := by omega
      simpa [this] using hz
    have hs : EvalB P env'' (.op .succ [.op .head [.var 2]])
        (.nat (k / b + 1)) 3 S2 :=
      op1 hhq (by simp [evalOp]) (by simp only [sizeNat]; omega)
    have hlit : EvalB P env'' (.lit (.list [.nat 0])) (.list [.nat 0]) 1
        (frameSize env'' + 3) :=
      EvalB.lit le_rfl (by omega)
        (by simp only [sizeList, sizeCons, sizeNil, sizeNat, h0]; omega)
    have hc : EvalB P env''
        (.op .cons [.op .succ [.op .head [.var 2]], .lit (.list [.nat 0])])
        (.list (.nat (k / b + 1) :: [.nat 0])) (3 + 1 + 1) S2 :=
      cons2 hs hlit (by rw [sizeNat]; omega)
        (by simp only [sizeCons, sizeNil, sizeNat, h0]; omega)
    have hv : qrV (k + 1) b = .list (.nat (k / b + 1) :: [.nat 0]) := by
      obtain ⟨e1, e2⟩ := qr_step_wrap k b hb (by omega)
      simp [qrV, e1, e2]
    rw [hv]
    exact (EvalB.iteTrue hz1 hc).mono (by omega) le_rfl
  · have hz1 : EvalB P env'' (.op .isZero [subE (y + 3) 0]) (.nat 0)
        (3 * r + 3 + 1) S2 := by
      have : b - r ≠ 0 := by omega
      simpa [this] using hz
    have hvr : EvalB P env'' (.var 0) (.nat r) 1 S2 :=
      EvalB.var hr0 le_rfl (by omega) (by rw [sizeNat]; omega)
    have hnil : EvalB P env'' (.op .nil []) (.list []) (0 + 1)
        (frameSize env'' + 4) :=
      EvalB.op (ListB.nil (by omega)) (by simp [evalOp])
        (by rw [sizeNil, sizeList, sizeNil]; omega)
    have hin : EvalB P env'' (.op .cons [.var 0, .op .nil []])
        (.list (.nat r :: [])) (1 + (0 + 1) + 1) (frameSize env'' + 4 * s + 20) :=
      cons2 (hvr.mono le_rfl le_rfl |> fun _ =>
          (EvalB.var (P := P) (S := frameSize env'' + 4 * s + 20) hr0 le_rfl
            (by omega) (by rw [sizeNat]; omega)))
        hnil (by rw [sizeNat]; omega)
        (by simp only [sizeNil, sizeNat]; omega)
    have hc : EvalB P env''
        (.op .cons [.op .head [.var 2], .op .cons [.var 0, .op .nil []]])
        (.list (.nat (k / b) :: [.nat r])) (2 + (1 + (0 + 1) + 1) + 1) S2 :=
      cons2 hhq hin (by rw [sizeNat]; omega)
        (by simp only [sizeCons, sizeNil, sizeNat]; omega)
    have hv : qrV (k + 1) b = .list (.nat (k / b) :: [.nat r]) := by
      obtain ⟨e1, e2⟩ := qr_step_keep k b hb (by omega)
      simp [qrV, e1, e2, hr]
    rw [hv]
    exact (EvalB.iteFalse hz1 hc).mono (by omega) le_rfl

theorem divMod_evalB {env : List V} {x y a b s : ℕ}
    (hx : env[x]? = some (.nat a)) (hy : env[y]? = some (.nat b)) (hb : 0 < b)
    (ha : a.size ≤ s) (hbs : b.size ≤ s) :
    EvalB P env (divModE x y) (qrV a b) (a * (3 * b + 31) + 3)
      (divSpace (frameSize env) s) := by
  set f := frameSize env with hf
  have hS : divSpace f s = 6 * f + 60 * s + 300 := rfl
  rw [hS]
  have h00 : qrV 0 b = .list [.nat 0, .nat 0] := by simp [qrV]
  have hfold : FoldB P env (divStepE y) 0 a (qrV 0 b) (qrV a b)
      (a * (3 * b + 30 + 1)) (6 * f + 60 * s + 300) := by
    refine FoldB.of_steps (fun i => qrV i b) a (3 * b + 30)
      (5 * f + 44 * s + 220) (2 * s + 6) (s + 1) _ ?_ ?_ (by omega) (by omega)
    · intro i hi
      have si : i.size ≤ s := le_trans (Nat.size_le_size (by omega)) ha
      have si1 : (i + 1).size ≤ s := le_trans (Nat.size_le_size (by omega)) ha
      exact divStep_evalB hy hb hbs si si1
    · intro i hi
      exact qrV_size i b s (le_trans (Nat.size_le_size hi) ha)
  rw [h00] at hfold
  have h0 : (0 : ℕ).size = 0 := by simp
  have hc : EvalB P env (.var x) (.nat a) 1 (6 * f + 60 * s + 300) :=
    EvalB.var hx le_rfl (by omega) (by rw [sizeNat]; omega)
  have hi : EvalB P env (.lit (.list [.nat 0, .nat 0])) (.list [.nat 0, .nat 0]) 1
      (f + 6) :=
    EvalB.lit le_rfl (by omega)
      (by simp only [sizeList, sizeCons, sizeNil, sizeNat, h0]; omega)
  refine (EvalB.fold hc hi hfold (by rw [sizeNat]; omega)).mono ?_ le_rfl
  have : a * (3 * b + 30 + 1) = a * (3 * b + 31) := by ring
  omega

end RegisterAutomata.PSpace.Lang.Lib
