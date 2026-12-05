import RegisterAutomata.Dense.DenseIndex
import RegisterAutomata.Arithmetic.MatrixResidue

/-! Connect actual dense automata to the scalar modular program through
explicit finite state numbering. Transition entry lookup still uses a
finite alphabet sum: no machine-space bound is claimed here. -/
namespace RegisterAutomata.DenseProgram
open scoped BigOperators Kronecker
attribute [local instance] Dense.valueLT

theorem submatrix_pow {S : Type} [Fintype S] [DecidableEq S] {n : Nat}
    (e : Fin n ≃ S) (M : Matrix S S Int) (d : Nat) :
    (M.submatrix e e)^d = (M^d).submatrix e e := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [pow_succ, ih, Matrix.submatrix_mul_equiv, ← pow_succ]

theorem submatrix_total {S : Type} [Fintype S] [DecidableEq S] {n : Nat}
    (e : Fin n ≃ S) (M : Matrix S S Int)
    (u : Matrix (Unit × Unit) S Int) (v : Matrix S (Unit × Unit) Int) (L : Nat) :
    MatrixResidue.total (M.submatrix e e)
      (u.submatrix (fun _ : Unit => ((),())) e)
      (v.submatrix e (fun _ : Unit => ((),()))) L =
      ∑ d ∈ Finset.range (L+1), (u * M^d * v) ((),()) ((),()) := by
  unfold MatrixResidue.total
  apply Finset.sum_congr rfl
  intro d _
  rw [submatrix_pow, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rfl

variable {a q₁ q₂ k₁ k₂ : Nat}

abbrev size (q₁ k₁ q₂ k₂ L : Nat) :=
  (q₁*(L+1)^k₁ + q₂*(L+1)^k₂)*(q₁*(L+1)^k₁ + q₂*(L+1)^k₂)

def matrix (A : Automaton a q₁ k₁ 0) (B : Automaton a q₂ k₂ 0) (L : Nat) :
    Matrix (Fin (size q₁ k₁ q₂ k₂ L)) (Fin (size q₁ k₁ q₂ k₂ L)) Int :=
  (MatrixSquare.squareTransition (DenseMatrix.transition (DenseMatrix.representatives L) A B)).submatrix
    (DenseIndex.squareEquiv q₁ k₁ q₂ k₂ L) (DenseIndex.squareEquiv q₁ k₁ q₂ k₂ L)

def initial (A : Automaton a q₁ k₁ 0) (B : Automaton a q₂ k₂ 0) (L : Nat) :
    Matrix Unit (Fin (size q₁ k₁ q₂ k₂ L)) Int :=
  let u := DenseMatrix.initial (DenseMatrix.representatives L) A B
  (u ⊗ₖ u).submatrix (fun _ : Unit => ((),())) (DenseIndex.squareEquiv q₁ k₁ q₂ k₂ L)

def final (A : Automaton a q₁ k₁ 0) (B : Automaton a q₂ k₂ 0) (L : Nat) :
    Matrix (Fin (size q₁ k₁ q₂ k₂ L)) Unit Int :=
  let v := DenseMatrix.final (DenseMatrix.representatives L) A B
  (v ⊗ₖ v).submatrix (DenseIndex.squareEquiv q₁ k₁ q₂ k₂ L) (fun _ : Unit => ((),()))

theorem total_eq_square (A : Automaton a q₁ k₁ 0) (B : Automaton a q₂ k₂ 0) (L : Nat) :
    MatrixResidue.total (matrix A B L) (initial A B L) (final A B L) L =
      DenseMatrix.square (DenseMatrix.representatives L) A B L := by
  classical
  unfold matrix initial final
  rw [submatrix_total]
  simp only [DenseMatrix.square, MatrixSquare.boundedSquareCount, MatrixSquare.squareCount]
  congr! 12

def check (A : Automaton a q₁ k₁ 0) (B : Automaton a q₂ k₂ 0) (L : Nat) : Bool :=
  MatrixResidue.checkZero (matrix A B L) (initial A B L) (final A B L) L
    (DenseMatrix.squareHeight (DenseMatrix.representatives L) a L)

theorem check_iff_square_zero (A : Automaton a q₁ k₁ 0) (B : Automaton a q₂ k₂ 0)
    (hA : Dense.Unambiguous A) (hB : Dense.Unambiguous B) (L : Nat) :
    check A B L = true ↔ DenseMatrix.square (DenseMatrix.representatives L) A B L = 0 := by
  have hb := DenseMatrix.square_bounds (DenseMatrix.representatives L) A B hA hB L
  have h0 : 0 ≤ MatrixResidue.total (matrix A B L) (initial A B L) (final A B L) L :=
    (total_eq_square A B L).symm ▸ hb.1
  have hH : MatrixResidue.total (matrix A B L) (initial A B L) (final A B L) L <
      (2 : Int)^(DenseMatrix.squareHeight (DenseMatrix.representatives L) a L) :=
    (total_eq_square A B L).symm ▸ hb.2
  rw [check, MatrixResidue.checkZero_iff _ _ _ _ _ h0 hH, total_eq_square]

def decideEquivalent (A : Automaton a q₁ k₁ 0) (B : Automaton a q₂ k₂ 0) : Bool :=
  check A B (Dense.equivalenceBound q₁ k₁ q₂ k₂)

/-- Unconditional finite program, correct for every pair of unambiguous dense
automata. No semantic oracle and no tested-word assumption is an input. -/
theorem decideEquivalent_correct (A : Automaton a q₁ k₁ 0) (B : Automaton a q₂ k₂ 0)
    (hA : Dense.Unambiguous A) (hB : Dense.Unambiguous B) :
    decideEquivalent A B = true ↔ Dense.Equivalent A B := by
  rw [decideEquivalent, check_iff_square_zero A B hA hB,
    DenseMatrix.square_zero_iff_equivalent A B hA hB]

end RegisterAutomata.DenseProgram
