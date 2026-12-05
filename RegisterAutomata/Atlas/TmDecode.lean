import Mathlib.Computability.Partrec

/-!
Binary coding of bit lists as natural numbers with a leading `1`, and a primitive recursive
decoder.
-/

namespace TmChainAux

/-- `numOf x`: the number whose binary numeral is `1` followed by the bits of `x`. -/
def numOf (x : List Bool) : ℕ := x.foldl (fun a b => 2 * a + cond b 1 0) 1

/-- One decoding step: strip the lowest bit (unless at most `1` is left). -/
def decStep (p : ℕ × List Bool) : ℕ × List Bool :=
  if p.1 ≤ 1 then p else (p.1 / 2, (p.1 % 2 == 1) :: p.2)

/-- The decoder. -/
def decNum (n : ℕ) : List Bool := (decStep^[n] (n, [])).2

theorem numOf_append (x : List Bool) (b : Bool) :
    numOf (x ++ [b]) = 2 * numOf x + cond b 1 0 := by
  simp [numOf, List.foldl_append]

theorem one_le_numOf (x : List Bool) : 1 ≤ numOf x := by
  induction x using List.reverseRecOn with
  | nil => simp [numOf]
  | append_singleton x b ih => rw [numOf_append]; omega

theorem length_lt_numOf (x : List Bool) : x.length < numOf x := by
  induction x using List.reverseRecOn with
  | nil => simp [numOf]
  | append_singleton x b ih => rw [numOf_append]; simp; omega

theorem decStep_iter_one (j : ℕ) (l : List Bool) : decStep^[j] (1, l) = (1, l) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply]; simpa [decStep] using ih

theorem decStep_iter (x : List Bool) : ∀ (j : ℕ) (l : List Bool), x.length ≤ j →
    decStep^[j] (numOf x, l) = (1, x ++ l) := by
  induction x using List.reverseRecOn with
  | nil => intro j l _; simpa [numOf] using decStep_iter_one j l
  | append_singleton x b ih =>
    intro j l hj
    simp only [List.length_append, List.length_singleton] at hj
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [Function.iterate_succ_apply, numOf_append]
    have h1 := one_le_numOf x
    have : decStep (2 * numOf x + cond b 1 0, l) = (numOf x, b :: l) := by
      have e1 : ¬ (2 * numOf x + cond b 1 0 ≤ 1) := by cases b <;> simp <;> omega
      have e2 : (2 * numOf x + cond b 1 0) / 2 = numOf x := by cases b <;> simp <;> omega
      have e3 : ((2 * numOf x + cond b 1 0) % 2 == 1) = b := by cases b <;> simp
      simp only [decStep, if_neg e1, e2, e3]
    rw [this, ih j _ (by omega)]
    simp

theorem decNum_numOf (x : List Bool) : decNum (numOf x) = x := by
  simp [decNum, decStep_iter x _ [] (le_of_lt (length_lt_numOf x))]

theorem primrec_decNum : Primrec decNum := by
  have hstep : Primrec decStep := by
    unfold decStep
    refine Primrec.ite (Primrec.nat_le.comp Primrec.fst (Primrec.const 1)) Primrec.id ?_
    refine Primrec.pair (Primrec.nat_div.comp Primrec.fst (Primrec.const 2)) ?_
    refine Primrec.list_cons.comp ?_ Primrec.snd
    exact Primrec.beq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) (Primrec.const 1)
  have : Primrec fun n : ℕ => decStep^[n] (n, []) :=
    Primrec.nat_iterate Primrec.id (Primrec.pair Primrec.id (Primrec.const []))
      (hstep.comp Primrec.snd).to₂
  exact Primrec.snd.comp this

end TmChainAux
