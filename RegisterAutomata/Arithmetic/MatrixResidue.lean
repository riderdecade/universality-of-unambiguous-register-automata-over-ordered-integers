import RegisterAutomata.Arithmetic.MatrixEntry
import RegisterAutomata.Arithmetic.ModularZero

/-! Scalar modular evaluation of a bounded matrix-power sum. The executable
program calls only matrix entries and modular scalar operations, and uses
tail accumulators instead of allocating a list of words or matrix powers. -/
namespace RegisterAutomata.MatrixResidue
open scoped BigOperators
open MatrixEntry

variable {n : Nat}

def total (M : Matrix (Fin n) (Fin n) Int) (u : Matrix Unit (Fin n) Int)
    (v : Matrix (Fin n) Unit Int) (L : Nat) : Int :=
  ∑ e ∈ Finset.range (L+1), (u * M^e * v) () ()

def residue (m : Nat) (M : Matrix (Fin n) (Fin n) Int)
    (u : Matrix Unit (Fin n) Int) (v : Matrix (Fin n) Unit Int) (L : Nat) : ZMod m :=
  foldSum (fun e => sumFin (fun j =>
    sumFin (fun i => (u () i : ZMod m) * modEntry m M e i j) * (v j () : ZMod m))) (L+1) 0

theorem residue_eq (m : Nat) (M : Matrix (Fin n) (Fin n) Int)
    (u : Matrix Unit (Fin n) Int) (v : Matrix (Fin n) Unit Int) (L : Nat) :
    residue m M u v L = (total M u v L : ZMod m) := by
  simp only [residue, foldSum_eq, zero_add, sumFin_eq, modEntry_eq,
    total, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

theorem residue_zero_iff (m : Nat) (M : Matrix (Fin n) (Fin n) Int)
    (u : Matrix Unit (Fin n) Int) (v : Matrix (Fin n) Unit Int) (L : Nat) :
    residue m M u v L = 0 ↔ total M u v L % (m : Int) = 0 := by
  rw [residue_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]

def checkThrough (M : Matrix (Fin n) (Fin n) Int) (u : Matrix Unit (Fin n) Int)
    (v : Matrix (Fin n) Unit Int) (L : Nat) : Nat → Bool
  | 0 => true
  | m+1 => decide (residue (m+1) M u v L = 0) && checkThrough M u v L m

theorem checkThrough_iff (M : Matrix (Fin n) (Fin n) Int) (u : Matrix Unit (Fin n) Int)
    (v : Matrix (Fin n) Unit Int) (L B : Nat) :
    checkThrough M u v L B = true ↔ ∀ m : Nat, 1 ≤ m → m ≤ B →
      total M u v L % (m : Int) = 0 := by
  induction B with
  | zero =>
      constructor
      · intro _ m hm hb; omega
      · intro _; rfl
  | succ B ih =>
      rw [checkThrough, Bool.and_eq_true, decide_eq_true_eq, residue_zero_iff, ih]
      constructor
      · rintro ⟨hB,h⟩ m hm hb
        by_cases he : m = B+1
        · simpa only [he] using hB
        · exact h m hm (by omega)
      · intro h
        exact ⟨h (B+1) (by omega) (by omega), fun m hm hb => h m hm (by omega)⟩

def checkZero (M : Matrix (Fin n) (Fin n) Int) (u : Matrix Unit (Fin n) Int)
    (v : Matrix (Fin n) Unit Int) (L H : Nat) : Bool := checkThrough M u v L (4*(H+1))

/-- Actual scalar modular program correctness. Its magnitude hypotheses are
discharged for the automaton square sum separately; no space bound is assumed. -/
theorem checkZero_iff (M : Matrix (Fin n) (Fin n) Int) (u : Matrix Unit (Fin n) Int)
    (v : Matrix (Fin n) Unit Int) (L H : Nat)
    (h0 : 0 ≤ total M u v L) (hH : total M u v L < (2 : Int)^H) :
    checkZero M u v L H = true ↔ total M u v L = 0 := by
  rw [checkZero, checkThrough_iff]
  exact (ModularZero.integer_zero_iff_all_mod _ H h0 hH).symm

end RegisterAutomata.MatrixResidue
