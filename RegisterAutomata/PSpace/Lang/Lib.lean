import RegisterAutomata.PSpace.Lang.Examples

/-!
Verified AL building blocks: addition, halving with parity, and the binary
encoding `writeNat` used by the input codec.
-/

namespace RegisterAutomata.PSpace.Lang.Lib

open RegisterAutomata.PSpace
open RegisterAutomata.PSpace.Lang.Examples

variable {F : Type} [Fintype F] [DecidableEq F] {P : Program F}

theorem sizeNat (n : ℕ) : V.size (.nat n) = n.size + 1 := by simp [V.size]

theorem frameSize_cons2 (a b : V) (env : List V) :
    frameSize (a :: b :: env) = frameSize env + 2 + V.size a + V.size b := by
  simp only [frameSize, List.length_cons, sizeCons]
  omega

theorem frameSize_cons1 (a : V) (env : List V) :
    frameSize (a :: env) = frameSize env + 1 + V.size a := by
  simp only [frameSize, List.length_cons, sizeCons]
  omega

/-- A unary operation applied to a subexpression. -/
theorem op1 {env : List V} {o : Op} {e : Expr F} {v w : V} {T S : ℕ}
    (he : EvalB P env e v T S) (hop : evalOp o [v] = some w)
    (hS : frameSize env + V.size v + V.size w ≤ S) :
    EvalB P env (.op o [e]) w (T + 1) S :=
  EvalB.op (ListB.one he (by omega)) hop (by simp only [sizeCons, sizeNil]; omega)

/-- `cons` of two subexpressions; the second may use a smaller bound `S2`. -/
theorem cons2 {env : List V} {a l : Expr F} {va : V} {vs : List V}
    {Ta Tl S2 S : ℕ} (ha : EvalB P env a va Ta S)
    (hl : EvalB P env l (.list vs) Tl S2) (h1 : S2 + V.size va ≤ S)
    (h2 : frameSize env + 2 * (V.size va + (2 + valuesSize vs)) + 2 ≤ S) :
    EvalB P env (.op .cons [a, l]) (.list (va :: vs)) (Ta + Tl + 1) S := by
  refine EvalB.op (ListB.two ha hl h1 (by rw [sizeList]; omega))
    (by simp [evalOp]) ?_
  simp only [sizeCons, sizeList, sizeNil]
  omega

/-! ### Addition -/

/-- `env[x] + env[y]`. -/
def addE {F : Type} (x y : ℕ) : Expr F :=
  .fold (.var y) (.var x) (.op .succ [.var 1])

def addSpace (f a b : ℕ) : ℕ := 2 * f + 8 * (a + b).size + 20

theorem add_evalB {env : List V} {x y a b : ℕ}
    (hx : env[x]? = some (.nat a)) (hy : env[y]? = some (.nat b)) :
    EvalB P env (addE x y) (.nat (a + b)) (3 * b + 3)
      (addSpace (frameSize env) a b) := by
  set f := frameSize env with hf
  set s := (a + b).size with hs
  have sa : a.size ≤ s := Nat.size_le_size (by omega)
  have sb : b.size ≤ s := Nat.size_le_size (by omega)
  have hS : addSpace f a b = 2 * f + 8 * s + 20 := rfl
  rw [hS]
  have hfold : FoldB P env (.op .succ [.var 1]) 0 b (.nat (a + 0)) (.nat (a + b))
      (b * (2 + 1)) (2 * f + 8 * s + 20) := by
    refine FoldB.of_steps (fun i => .nat (a + i)) b 2 (f + 4 * s + 6) (s + 1)
      (s + 1) _ ?_ ?_ (by omega) (by omega)
    · intro i hi
      have si : i.size ≤ s := Nat.size_le_size (by omega)
      have sai : (a + i).size ≤ s := Nat.size_le_size (by omega)
      have sai1 : (a + (i + 1)).size ≤ s := Nat.size_le_size (by omega)
      refine EvalB.op1var (v := .nat (a + i)) rfl
        (by simp [evalOp, Nat.add_assoc]) le_rfl ?_
      show frameSize (.nat i :: .nat (a + i) :: env) + _ + _ ≤ _
      rw [frameSize_cons2, ← hf]
      simp only [sizeNat]
      omega
    · intro i hi
      have : (a + i).size ≤ s := Nat.size_le_size (by omega)
      simp only [sizeNat]
      omega
  rw [Nat.add_zero] at hfold
  have hc : EvalB P env (.var y) (.nat b) 1 (2 * f + 8 * s + 20) :=
    EvalB.var hy le_rfl (by omega) (by rw [sizeNat]; omega)
  have hi : EvalB P env (.var x) (.nat a) 1 (f + s + 1) :=
    EvalB.var hx le_rfl (by omega) (by rw [sizeNat]; omega)
  exact (EvalB.fold hc hi hfold (by rw [sizeNat]; omega)).mono (by omega) le_rfl

/-! ### Halving with parity -/

/-- One counting step on the pair `[i / 2, i % 2]`. -/
def halfStepE {F : Type} : Expr F :=
  .ite (.op .isZero [.op .head [.op .tail [.var 1]]])
    (.op .cons [.op .head [.var 1], .lit (.list [.nat 1])])
    (.op .cons [.op .succ [.op .head [.var 1]], .lit (.list [.nat 0])])

/-- `[env[x] / 2, env[x] % 2]`. -/
def halfE {F : Type} (x : ℕ) : Expr F :=
  .fold (.var x) (.lit (.list [.nat 0, .nat 0])) halfStepE

def pairV (n : ℕ) : V := .list [.nat (n / 2), .nat (n % 2)]

def halfSpace (f n : ℕ) : ℕ := 2 * f + 20 * n.size + 120

theorem pairV_size (i s : ℕ) (h : i.size ≤ s) : V.size (pairV i) ≤ s + 6 := by
  have h2 : (i / 2).size ≤ s :=
    le_trans (Nat.size_le_size (Nat.div_le_self i 2)) h
  have h3 : (i % 2).size ≤ 1 := by
    have : i % 2 = 0 ∨ i % 2 = 1 := by omega
    rcases this with e | e <;> simp [e]
  simp only [pairV, sizeList, sizeCons, sizeNil, sizeNat]
  omega

theorem halfStep_evalB {env : List V} {i k s f : ℕ} (hk : i.size ≤ s)
    (hk1 : (i + 1).size ≤ s) (hf : frameSize env = f) (hke : k = i) :
    EvalB P (.nat k :: pairV i :: env) halfStepE (pairV (i + 1)) 20
      (f + 6 * s + 50) := by
  subst hke
  set env' : List V := .nat k :: pairV k :: env with henv
  have hp := pairV_size k s hk
  have hf' : frameSize env' ≤ f + s + s + 10 := by
    rw [henv, frameSize_cons2, hf, sizeNat]
    omega
  have h2 : (k / 2).size ≤ s :=
    le_trans (Nat.size_le_size (Nat.div_le_self k 2)) hk
  have h2' : (k / 2 + 1).size ≤ s :=
    le_trans (Nat.size_le_size (by omega)) hk1
  have hm : (k % 2).size ≤ 1 := by
    have : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases this with e | e <;> simp [e]
  set S := f + 6 * s + 50 with hS
  have hacc : env'[1]? = some (pairV k) := rfl
  have htl : EvalB P env' (.op .tail [.var 1]) (.list [.nat (k % 2)]) 2 S :=
    EvalB.op1var hacc (by simp [pairV, evalOp]) le_rfl
      (by simp only [sizeList, sizeCons, sizeNil, sizeNat]; omega)
  have hhd : EvalB P env' (.op .head [.op .tail [.var 1]]) (.nat (k % 2)) 3 S :=
    op1 htl (by simp [evalOp]) (by simp only [sizeList, sizeCons, sizeNil, sizeNat]; omega)
  have hz : EvalB P env' (.op .isZero [.op .head [.op .tail [.var 1]]])
      (.nat (if k % 2 = 0 then 1 else 0)) 4 S := by
    refine op1 hhd (by simp [evalOp]) ?_
    have : V.size (.nat (if k % 2 = 0 then 1 else 0)) ≤ 2 := by
      split <;> simp [V.size]
    rw [sizeNat]
    omega
  have hh : EvalB P env' (.op .head [.var 1]) (.nat (k / 2)) 2 S :=
    EvalB.op1var hacc (by simp [pairV, evalOp]) le_rfl
      (by simp only [sizeNat]; omega)
  have hlit : ∀ b : ℕ, b ≤ 1 → EvalB P env' (.lit (.list [.nat b]))
      (.list [.nat b]) 1 (frameSize env' + 4) := by
    intro b hb
    have : b.size ≤ 1 := le_trans (Nat.size_le_size hb) (by simp)
    exact EvalB.lit le_rfl (by omega)
      (by simp only [sizeList, sizeCons, sizeNil, sizeNat]; omega)
  by_cases hz0 : k % 2 = 0
  · have hz1 : EvalB P env' (.op .isZero [.op .head [.op .tail [.var 1]]])
        (.nat 1) 4 S := by simpa [hz0] using hz
    have hc : EvalB P env' (.op .cons [.op .head [.var 1], .lit (.list [.nat 1])])
        (.list (.nat (k / 2) :: [.nat 1])) (2 + 1 + 1) S :=
      cons2 hh (hlit 1 le_rfl) (by rw [sizeNat]; omega)
        (by
          have : (1 : ℕ).size = 1 := by simp
          simp only [sizeCons, sizeNil, sizeNat, this]; omega)
    have hv : pairV (k + 1) = .list (.nat (k / 2) :: [.nat 1]) := by
      have a : (k + 1) / 2 = k / 2 := by omega
      have b : (k + 1) % 2 = 1 := by omega
      simp [pairV, a, b]
    rw [hv]
    exact (EvalB.iteTrue hz1 hc).mono (by omega) le_rfl
  · have hz1 : EvalB P env' (.op .isZero [.op .head [.op .tail [.var 1]]])
        (.nat 0) 4 S := by simpa [hz0] using hz
    have hsucc : EvalB P env' (.op .succ [.op .head [.var 1]])
        (.nat (k / 2 + 1)) 3 S :=
      op1 hh (by simp [evalOp]) (by simp only [sizeNat]; omega)
    have hc : EvalB P env'
        (.op .cons [.op .succ [.op .head [.var 1]], .lit (.list [.nat 0])])
        (.list (.nat (k / 2 + 1) :: [.nat 0])) (3 + 1 + 1) S :=
      cons2 hsucc (hlit 0 (by omega)) (by rw [sizeNat]; omega)
        (by
          have : (0 : ℕ).size = 0 := by simp
          simp only [sizeCons, sizeNil, sizeNat, this]; omega)
    have hv : pairV (k + 1) = .list (.nat (k / 2 + 1) :: [.nat 0]) := by
      have a : (k + 1) / 2 = k / 2 + 1 := by omega
      have b : (k + 1) % 2 = 0 := by omega
      simp [pairV, a, b]
    rw [hv]
    exact (EvalB.iteFalse hz1 hc).mono (by omega) le_rfl

theorem half_evalB {env : List V} {x n : ℕ} (hx : env[x]? = some (.nat n)) :
    EvalB P env (halfE x) (pairV n) (21 * n + 3) (halfSpace (frameSize env) n) := by
  set f := frameSize env with hf
  set s := n.size with hs
  have hS : halfSpace f n = 2 * f + 20 * s + 120 := rfl
  rw [hS]
  have hp0 : pairV 0 = .list [.nat 0, .nat 0] := by simp [pairV]
  have hfold : FoldB P env halfStepE 0 n (pairV 0) (pairV n) (n * (20 + 1))
      (2 * f + 20 * s + 120) := by
    refine FoldB.of_steps pairV n 20 (f + 6 * s + 50) (s + 6) (s + 1) _
      ?_ ?_ (by omega) (by omega)
    · intro i hi
      have si : i.size ≤ s := Nat.size_le_size (by omega)
      have si1 : (i + 1).size ≤ s := Nat.size_le_size (by omega)
      exact halfStep_evalB si si1 hf.symm rfl
    · intro i hi
      exact pairV_size i s (Nat.size_le_size hi)
  rw [hp0] at hfold
  have hc : EvalB P env (.var x) (.nat n) 1 (2 * f + 20 * s + 120) :=
    EvalB.var hx le_rfl (by omega) (by rw [sizeNat]; omega)
  have h0 : (0 : ℕ).size = 0 := by simp
  have hi : EvalB P env (.lit (.list [.nat 0, .nat 0])) (.list [.nat 0, .nat 0]) 1
      (f + 6) :=
    EvalB.lit le_rfl (by omega)
      (by simp only [sizeList, sizeCons, sizeNil, sizeNat, h0]; omega)
  exact (EvalB.fold hc hi hfold (by rw [sizeNat]; omega)).mono (by omega) le_rfl

end RegisterAutomata.PSpace.Lang.Lib
