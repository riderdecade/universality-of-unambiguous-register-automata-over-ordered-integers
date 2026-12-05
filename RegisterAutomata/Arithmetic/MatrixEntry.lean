import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Entry-wise divide-and-conquer powering, with scalar tail-accumulator
summation. No power matrix is constructed by the definition. The correctness
theorem is generic over semirings; space bounds require a machine model. -/
namespace RegisterAutomata.MatrixEntry
open scoped BigOperators

def foldSum {R : Type} [Add R] (f : Nat → R) : Nat → R → R
  | 0, acc => acc
  | n+1, acc => foldSum f n (acc + f n)

theorem foldSum_eq {R : Type} [AddCommMonoid R] (f : Nat → R) (n : Nat) (acc : R) :
    foldSum f n acc = acc + ∑ i ∈ Finset.range n, f i := by
  induction n generalizing acc with
  | zero => simp [foldSum]
  | succ n ih => simp [foldSum, ih, Finset.sum_range_succ, add_comm, add_left_comm]

def sumFin {R : Type} [AddMonoid R] {n : Nat} (f : Fin n → R) : R :=
  foldSum (fun i => if h : i < n then f ⟨i,h⟩ else 0) n 0

theorem sumFin_eq {R : Type} [AddCommMonoid R] {n : Nat} (f : Fin n → R) :
    sumFin f = ∑ i, f i := by
  rw [sumFin, foldSum_eq, zero_add, ← Fin.sum_univ_eq_sum_range]
  simp

def powerEntry {R : Type} [Semiring R] {n : Nat} (M : Matrix (Fin n) (Fin n) R) :
    Nat → Nat → Fin n → Fin n → R
  | 0, _, i, j => if i = j then 1 else 0
  | fuel+1, e, i, j =>
      if e = 0 then (if i = j then 1 else 0)
      else
        let sq := fun x y => sumFin (fun z =>
          powerEntry M fuel (e/2) x z * powerEntry M fuel (e/2) z y)
        if e % 2 = 0 then sq i j else sumFin (fun z => sq i z * M z j)

theorem powerEntry_eq {R : Type} [Semiring R] {n : Nat} (M : Matrix (Fin n) (Fin n) R)
    (fuel e : Nat) (he : e < 2^fuel) (i j : Fin n) :
    powerEntry M fuel e i j = (M^e) i j := by
  induction fuel generalizing e i j with
  | zero =>
      have hz : e = 0 := by simpa using he
      subst e
      simp [powerEntry, Matrix.one_apply]
  | succ fuel ih =>
      by_cases hz : e = 0
      · subst e; simp [powerEntry, Matrix.one_apply]
      · have hh : e/2 < 2^fuel := by
          rw [pow_succ] at he
          omega
        have hs (x y : Fin n) :
            sumFin (fun z => powerEntry M fuel (e/2) x z * powerEntry M fuel (e/2) z y) =
              (M^(e/2) * M^(e/2)) x y := by
          rw [sumFin_eq]
          simp_rw [ih (e/2) hh]
          rfl
        simp only [powerEntry, if_neg hz]
        split_ifs with hm
        · rw [hs, ← pow_add]
          have heq : e/2+e/2 = e := by omega
          rw [heq]
        · simp_rw [hs]
          rw [sumFin_eq]
          change ((M^(e/2) * M^(e/2)) * M) i j = _
          rw [← pow_add, ← pow_succ]
          have hmod := Nat.mod_lt e (by decide : 0 < 2)
          have heq : e/2+e/2+1 = e := by omega
          rw [heq]

def entry {R : Type} [Semiring R] {n : Nat} (M : Matrix (Fin n) (Fin n) R)
    (e : Nat) (i j : Fin n) : R := powerEntry M (Nat.log2 e + 1) e i j

theorem entry_eq {R : Type} [Semiring R] {n : Nat} (M : Matrix (Fin n) (Fin n) R)
    (e : Nat) (i j : Fin n) : entry M e i j = (M^e) i j := by
  apply powerEntry_eq
  rw [Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by decide) e

def modEntry {n : Nat} (m : Nat) (M : Matrix (Fin n) (Fin n) Int)
    (e : Nat) (i j : Fin n) : ZMod m := entry (fun x y => (M x y : ZMod m)) e i j

theorem modEntry_eq {n : Nat} (m : Nat) (M : Matrix (Fin n) (Fin n) Int)
    (e : Nat) (i j : Fin n) : modEntry m M e i j = ((M^e) i j : ZMod m) := by
  let C : Matrix (Fin n) (Fin n) (ZMod m) := fun x y => (M x y : ZMod m)
  have h (e : Nat) : C^e = (fun x y => ((M^e) x y : ZMod m)) := by
    induction e with
    | zero => ext x y; simp [Matrix.one_apply]
    | succ e ih =>
        rw [pow_succ, pow_succ, ih]
        ext x y
        simp [Matrix.mul_apply, C]
  rw [modEntry, entry_eq]
  change (C^e) i j = _
  rw [h]

end RegisterAutomata.MatrixEntry
