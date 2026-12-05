import RegisterAutomata.PSpace.Lang.Lib
import RegisterAutomata.Encoding.BinaryCodec

/-!
The binary number encoding of the input codec, `BinaryCodec.writeNat`, as two
verified AL functions that prepend bits to a list.
-/

namespace RegisterAutomata.PSpace.Lang.Lib

open RegisterAutomata.PSpace
open RegisterAutomata.PSpace.Lang.Examples

variable {F : Type} [Fintype F] [DecidableEq F] {P : Program F}

/-- Emit one digit `d` for every binary digit of the first argument. -/
def digitBody {F : Type} (d : Expr F) (r : F) : Expr F :=
  .letE (halfE 0)
    (.ite (.op .isZero [.op .head [.var 0]])
      (.op .cons [d, .var 2])
      (.op .cons [d, .call r [.op .head [.var 0], .var 2]]))

def digitSpace (k V s : ℕ) : ℕ := k * (24 * V + 48 * s + 300) + 24 * V + 60 * s + 400

theorem digitSpace_step (k k' V s : ℕ) (h : k' + 1 ≤ k) :
    digitSpace k' V s + (24 * V + 48 * s + 300) ≤ digitSpace k V s := by
  have key : ∀ c r : ℕ, k' * c + r + c ≤ k * c + r := by
    intro c r
    have h1 : (k' + 1) * c ≤ k * c := Nat.mul_le_mul_right _ h
    have h2 : k' * c + r + c = (k' + 1) * c + r := by ring
    rw [h2]
    exact Nat.add_le_add_right h1 r
  have e : ∀ j, digitSpace j V s =
      j * (24 * V + 48 * s + 300) + (24 * V + 60 * s + 400) := by
    intro j
    unfold digitSpace
    ring
  rw [e, e]
  exact key _ _

theorem size_half (n : ℕ) (h : 2 ≤ n) : (n / 2).size + 1 ≤ n.size := by
  have hpos : 0 < (n / 2).size := Nat.size_pos.mpr (by omega)
  have h1 : 2 ^ ((n / 2).size - 1) ≤ n / 2 := Nat.lt_size.mp (by omega)
  have h2 : 2 ^ ((n / 2).size) ≤ n := by
    have e : 2 ^ ((n / 2).size) = 2 * 2 ^ ((n / 2).size - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega
  exact Nat.lt_size.mpr h2

theorem digits_evalB {F : Type} [Fintype F] [DecidableEq F] {P : Program F}
    (d : Expr F) (r : F) (hbody : P.body r = digitBody d r) (ha : P.arity r = 2)
    (b : ℕ → Bool) (out : ℕ → List Bool)
    (hout : ∀ n, out n = b n :: (if n / 2 = 0 then [] else out (n / 2)))
    (hlen : ∀ n, (out n).length ≤ n.size + 1)
    (hd : ∀ (n : ℕ) (env : List V), env[0]? = some (pairV n) → ∀ S,
      frameSize env + n.size + 20 ≤ S →
      EvalB P env d (.nat (if b n then 1 else 0)) 5 S)
    (s W : ℕ) (n : ℕ) (vs : List V) (hs : n.size ≤ s) (hW : valuesSize vs ≤ W) :
    EvalB P [.nat n, .list vs] (digitBody d r) (.list (bitL (out n) ++ vs))
      (60 * n + 30 * (n.size + 1)) (digitSpace n.size W s) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      set env : List V := [.nat n, .list vs] with henv
      set env' : List V := pairV n :: env with henv'
      have hf : frameSize env ≤ s + W + 6 := by
        simp only [henv, frameSize, List.length_cons, List.length_nil, sizeCons,
          sizeNil, sizeNat, sizeList]
        omega
      have hp := pairV_size n s hs
      have hf' : frameSize env' ≤ 2 * s + W + 14 := by
        rw [henv', frameSize_cons1]
        omega
      have hhalf : EvalB P env (halfE 0) (pairV n) (21 * n + 3)
          (halfSpace (frameSize env) n) := half_evalB (by simp [henv])
      have hsh : halfSpace (frameSize env) n ≤ 22 * s + 2 * W + 140 := by
        unfold halfSpace
        omega
      have hbit : V.size (.nat (if b n then 1 else 0)) ≤ 2 := sizeBit _
      have h2 : (n / 2).size ≤ s :=
        le_trans (Nat.size_le_size (Nat.div_le_self n 2)) hs
      have hm : (n % 2).size ≤ 1 := by
        have : n % 2 = 0 ∨ n % 2 = 1 := by omega
        rcases this with e | e <;> simp [e]
      have hacc : env'[0]? = some (pairV n) := rfl
      have hvar2 : env'[2]? = some (.list vs) := rfl
      have hbase : digitSpace n.size W s ≥ 24 * W + 60 * s + 400 := by
        unfold digitSpace
        omega
      have head_eval : ∀ S, frameSize env' + 3 * s + 20 ≤ S →
          EvalB P env' (.op .head [.var 0]) (.nat (n / 2)) 2 S := by
        intro S hS
        have hps := pairV_size n s hs
        exact EvalB.op1var hacc (by simp [pairV, evalOp]) le_rfl
          (by rw [sizeNat]; omega)
      have zero_eval : ∀ S, frameSize env' + 3 * s + 20 ≤ S →
          EvalB P env' (.op .isZero [.op .head [.var 0]])
            (.nat (if n / 2 = 0 then 1 else 0)) 3 S := by
        intro S hS
        have hsz : V.size (.nat (if n / 2 = 0 then 1 else 0)) ≤ 2 := by
          split <;> simp [V.size]
        refine op1 (head_eval S hS) (by simp [evalOp]) ?_
        rw [sizeNat]
        omega
      by_cases hz : n / 2 = 0
      · set S' := 8 * W + 12 * s + 120 with hS'
        have hout' : out n = [b n] := by rw [hout n, if_pos hz]
        have hc : EvalB P env' (.op .isZero [.op .head [.var 0]]) (.nat 1) 3 S' := by
          simpa [hz] using zero_eval S' (by omega)
        have hdig := hd n env' hacc S' (by omega)
        have htail : EvalB P env' (.var 2) (.list vs) 1
            (frameSize env' + V.size (.list vs)) :=
          EvalB.var hvar2 le_rfl (by omega) (by omega)
        have hcons : EvalB P env' (.op .cons [d, .var 2])
            (.list (.nat (if b n then 1 else 0) :: vs)) (5 + 1 + 1) S' :=
          cons2 hdig htail (by rw [sizeList]; omega) (by omega)
        have hval : (.list (bitL (out n) ++ vs) : V) =
            .list (.nat (if b n then 1 else 0) :: vs) := by
          rw [hout']
          rfl
        rw [hval]
        have hite := EvalB.iteTrue (n := .op .cons [d, .call r [.op .head [.var 0], .var 2]])
          hc hcons
        have hlet := EvalB.letE (S := digitSpace n.size W s) hhalf hite
          (by omega) (by simp only [savedFrameSize]; omega)
        exact hlet.mono (by omega) le_rfl
      · have hn2 : 2 ≤ n := by omega
        have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
        have hsz := size_half n hn2
        have hrec := ih (n / 2) hlt h2
        have hlen2 := hlen (n / 2)
        have hb2 := bitL_size (out (n / 2))
        set R := digitSpace (n / 2).size W s with hR
        set Sc := R + frameSize env' + 8 * W + 20 * s + 80 with hSc
        have hout' : out n = b n :: out (n / 2) := by rw [hout n, if_neg hz]
        have hc : EvalB P env' (.op .isZero [.op .head [.var 0]]) (.nat 0) 3 Sc := by
          simpa [hz] using zero_eval Sc (by omega)
        have hh := head_eval Sc (by omega)
        have htail : EvalB P env' (.var 2) (.list vs) 1
            (frameSize env' + V.size (.list vs)) :=
          EvalB.var hvar2 le_rfl (by omega) (by omega)
        have hargs : ListB P env' [.op .head [.var 0], .var 2]
            [.nat (n / 2), .list vs] (2 + 1) Sc :=
          ListB.two hh htail (by rw [sizeNat, sizeList]; omega)
            (by rw [sizeNat, sizeList]; omega)
        have hcall : EvalB P env' (.call r [.op .head [.var 0], .var 2])
            (.list (bitL (out (n / 2)) ++ vs))
            (2 + 1 + (60 * (n / 2) + 30 * ((n / 2).size + 1)) + 1) Sc :=
          EvalB.call (f := r) hargs (by simp [ha])
            (by rw [hbody]; exact hrec) le_rfl
            (by simp only [savedFrameSize]; omega)
        set Sk := Sc + 8 * W + 12 * s + 80 with hSk
        have hdig' := hd n env' hacc Sk (by omega)
        have hsum : valuesSize (bitL (out (n / 2)) ++ vs) ≤ 2 * s + 2 + W := by
          have e : valuesSize (bitL (out (n / 2)) ++ vs) =
              valuesSize (bitL (out (n / 2))) + valuesSize vs := by
            simp [valuesSize]
          omega
        have hcons : EvalB P env'
            (.op .cons [d, .call r [.op .head [.var 0], .var 2]])
            (.list (.nat (if b n then 1 else 0) :: (bitL (out (n / 2)) ++ vs)))
            (5 + (2 + 1 + (60 * (n / 2) + 30 * ((n / 2).size + 1)) + 1) + 1) Sk :=
          cons2 hdig' hcall (by omega) (by omega)
        have hc' : EvalB P env' (.op .isZero [.op .head [.var 0]]) (.nat 0) 3 Sk := by
          simpa [hz] using zero_eval Sk (by omega)
        have hite := EvalB.iteFalse (y := .op .cons [d, .var 2]) hc' hcons
        have hstep := digitSpace_step n.size (n / 2).size W s hsz
        have hfinal : Sk + savedFrameSize env ≤ digitSpace n.size W s := by
          have h1 : Sk = R + frameSize env' + 16 * W + 32 * s + 160 := by omega
          simp only [savedFrameSize]
          omega
        have hlet := EvalB.letE (S := digitSpace n.size W s) hhalf hite
          (by omega) hfinal
        have hval : (.list (bitL (out n) ++ vs) : V) =
            .list (.nat (if b n then 1 else 0) :: (bitL (out (n / 2)) ++ vs)) := by
          rw [hout']
          rfl
        rw [hval]
        refine hlet.mono ?_ le_rfl
        omega

/-! ### The two instances and `writeNat` -/

def payBits (n : ℕ) : List Bool := BinaryCodec.payload (BinaryBudget.width n) n

def onesBits (n : ℕ) : List Bool := List.replicate (BinaryBudget.width n) true

theorem width_small (n : ℕ) (h : n / 2 = 0) : BinaryBudget.width n = 1 := by
  unfold BinaryBudget.width
  rw [Nat.log_of_lt (by omega)]

theorem width_big (n : ℕ) (h : n / 2 ≠ 0) :
    BinaryBudget.width n = BinaryBudget.width (n / 2) + 1 := by
  unfold BinaryBudget.width
  rw [Nat.log_of_one_lt_of_le (b := 2) (n := n) (by omega) (by omega)]

theorem width_le_size (n : ℕ) : BinaryBudget.width n ≤ n.size + 1 := by
  unfold BinaryBudget.width
  by_cases hn : n = 0
  · subst n
    simp
  · have hsize : n.size ≠ 0 := Nat.size_eq_zero.not.mpr hn
    have hlog : Nat.log 2 n < n.size :=
      Nat.log_lt_of_lt_pow' hsize (Nat.lt_size_self n)
    omega

theorem payBits_step (n : ℕ) :
    payBits n = decide (n % 2 = 1) :: (if n / 2 = 0 then [] else payBits (n / 2)) := by
  unfold payBits
  by_cases h : n / 2 = 0
  · rw [if_pos h, width_small n h]
    rfl
  · rw [if_neg h, width_big n h]
    rfl

theorem onesBits_step (n : ℕ) :
    onesBits n = true :: (if n / 2 = 0 then [] else onesBits (n / 2)) := by
  unfold onesBits
  by_cases h : n / 2 = 0
  · rw [if_pos h, width_small n h]
    rfl
  · rw [if_neg h, width_big n h]
    rfl

theorem payBits_length (n : ℕ) : (payBits n).length ≤ n.size + 1 := by
  rw [payBits, BinaryCodec.payload_length]
  exact width_le_size n

theorem onesBits_length (n : ℕ) : (onesBits n).length ≤ n.size + 1 := by
  rw [onesBits, List.length_replicate]
  exact width_le_size n

def payDigit {F : Type} : Expr F := .op .head [.op .tail [.var 0]]

def onesDigit {F : Type} : Expr F := .lit (.nat 1)

theorem payDigit_evalB (n : ℕ) (env : List V) (h : env[0]? = some (pairV n))
    (S : ℕ) (hS : frameSize env + n.size + 20 ≤ S) :
    EvalB P env payDigit (.nat (if decide (n % 2 = 1) then 1 else 0)) 5 S := by
  have hp := pairV_size n n.size le_rfl
  have hv : (if decide (n % 2 = 1) then 1 else 0) = n % 2 := by
    have : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases this with e | e <;> simp [e]
  rw [hv]
  have hm : (n % 2).size ≤ 1 := by
    have : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases this with e | e <;> simp [e]
  have ht : EvalB P env (.op .tail [.var 0]) (.list [.nat (n % 2)]) 2 S :=
    EvalB.op1var h (by simp [pairV, evalOp]) le_rfl
      (by simp only [sizeList, sizeCons, sizeNil, sizeNat]; omega)
  have hh : EvalB P env (.op .head [.op .tail [.var 0]]) (.nat (n % 2)) 3 S :=
    op1 ht (by simp [evalOp])
      (by simp only [sizeList, sizeCons, sizeNil, sizeNat]; omega)
  exact hh.mono (by omega) le_rfl

theorem onesDigit_evalB (n : ℕ) (env : List V) (S : ℕ)
    (hS : frameSize env + n.size + 20 ≤ S) :
    EvalB P env onesDigit (.nat (if (fun _ : ℕ => true) n then 1 else 0)) 5 S := by
  have : V.size (.nat 1) = 2 := sizeOne
  exact EvalB.lit (v := .nat 1) (by omega) (by omega) (by omega)

/-- `writeNat env[x]` prepended to the bit list `env[y]`; `o` and `r` are the two
digit functions. -/
def writeNatE {F : Type} (o r : F) (x y : ℕ) : Expr F :=
  .call o [.var x, .op .cons [.lit (.nat 0), .call r [.var x, .var y]]]

def writeSpace (f k W s : ℕ) : ℕ :=
  digitSpace k (W + 2 * s + 3) s + digitSpace k W s + 4 * f + 8 * W + 20 * s + 100

theorem writeNat_evalB {F : Type} [Fintype F] [DecidableEq F] {P : Program F}
    (o r : F) (hbo : P.body o = digitBody onesDigit o) (hao : P.arity o = 2)
    (hbr : P.body r = digitBody payDigit r) (har : P.arity r = 2)
    {env : List V} {x y n : ℕ} {vs : List V}
    (hx : env[x]? = some (.nat n)) (hy : env[y]? = some (.list vs))
    (s W : ℕ) (hs : n.size ≤ s) (hW : valuesSize vs ≤ W) :
    EvalB P env (writeNatE o r x y)
      (.list (bitL (BinaryCodec.writeNat n) ++ vs))
      (200 * n + 100 * (n.size + 1)) (writeSpace (frameSize env) n.size W s) := by
  set f := frameSize env with hf
  set D0 := digitSpace n.size W s with hD0
  set D1 := digitSpace n.size (W + 2 * s + 3) s with hD1
  set S := writeSpace f n.size W s with hS
  have hSv : S = D1 + D0 + 4 * f + 8 * W + 20 * s + 100 := rfl
  set Sp := D0 + f + 3 * W + 8 * s + 40 with hSp
  set Sc := Sp + f + 2 * W + 4 * s + 20 with hSc
  have hn1 : V.size (.nat n) ≤ s + 1 := by
    rw [sizeNat]
    omega
  have hvx : ∀ T, f + s + 1 ≤ T → EvalB P env (.var x) (.nat n) 1 T :=
    fun T hT => EvalB.var hx le_rfl (by omega) (by omega)
  have hvy : EvalB P env (.var y) (.list vs) 1 (f + V.size (.list vs)) :=
    EvalB.var hy le_rfl (by omega) (by omega)
  have hlv : V.size (.list vs) ≤ W + 2 := by
    rw [sizeList]
    omega
  have hargs : ListB P env [.var x, .var y] [.nat n, .list vs] (1 + 1) Sp :=
    ListB.two (hvx Sp (by omega)) hvy (by omega) (by omega)
  have hrp := digits_evalB (P := P) payDigit r hbr har
    (fun n => decide (n % 2 = 1)) payBits payBits_step payBits_length
    (fun n env h S hS => payDigit_evalB n env h S hS) s W n vs hs hW
  have hpay : EvalB P env (.call r [.var x, .var y])
      (.list (bitL (payBits n) ++ vs))
      (1 + 1 + (60 * n + 30 * (n.size + 1)) + 1) Sp :=
    EvalB.call (f := r) hargs (by simp [har]) (by rw [hbr]; exact hrp) le_rfl
      (by simp only [savedFrameSize, ← hf]; omega)
  have hplen : valuesSize (bitL (payBits n)) ≤ 2 * s + 2 := by
    have h1 := bitL_size (payBits n)
    have h2 := payBits_length n
    omega
  have hsum : valuesSize (bitL (payBits n) ++ vs) ≤ W + 2 * s + 2 := by
    have e : valuesSize (bitL (payBits n) ++ vs) =
        valuesSize (bitL (payBits n)) + valuesSize vs := by simp [valuesSize]
    omega
  have h0 : V.size (.nat 0) = 1 := sizeZero
  have hlit : EvalB P env (.lit (.nat 0)) (.nat 0) 1 Sc :=
    EvalB.lit le_rfl (by omega) (by omega)
  have hcons : EvalB P env (.op .cons [.lit (.nat 0), .call r [.var x, .var y]])
      (.list (.nat 0 :: (bitL (payBits n) ++ vs)))
      (1 + (1 + 1 + (60 * n + 30 * (n.size + 1)) + 1) + 1) Sc :=
    cons2 hlit hpay (by omega) (by omega)
  have hv' : valuesSize (.nat 0 :: (bitL (payBits n) ++ vs)) ≤ W + 2 * s + 3 := by
    rw [sizeCons]
    omega
  have hargs2 : ListB P env
      [.var x, .op .cons [.lit (.nat 0), .call r [.var x, .var y]]]
      [.nat n, .list (.nat 0 :: (bitL (payBits n) ++ vs))]
      (1 + (1 + (1 + 1 + (60 * n + 30 * (n.size + 1)) + 1) + 1)) S :=
    ListB.two (hvx S (by omega)) hcons (by omega)
      (by rw [sizeList]; omega)
  have hro := digits_evalB (P := P) onesDigit o hbo hao
    (fun _ => true) onesBits onesBits_step onesBits_length
    (fun n env _ S hS => onesDigit_evalB n env S hS) s (W + 2 * s + 3) n
    (.nat 0 :: (bitL (payBits n) ++ vs)) hs hv'
  have hcall : EvalB P env (writeNatE o r x y)
      (.list (bitL (onesBits n) ++ .nat 0 :: (bitL (payBits n) ++ vs)))
      (1 + (1 + (1 + 1 + (60 * n + 30 * (n.size + 1)) + 1) + 1) +
        (60 * n + 30 * (n.size + 1)) + 1) S :=
    EvalB.call (f := o) hargs2 (by simp [hao]) (by rw [hbo]; exact hro) le_rfl
      (by simp only [savedFrameSize, ← hf]; omega)
  have hval : (.list (bitL (BinaryCodec.writeNat n) ++ vs) : V) =
      .list (bitL (onesBits n) ++ .nat 0 :: (bitL (payBits n) ++ vs)) := by
    simp [bitL, BinaryCodec.writeNat, onesBits, payBits, List.map_append]
  rw [hval]
  exact hcall.mono (by omega) le_rfl

end RegisterAutomata.PSpace.Lang.Lib
