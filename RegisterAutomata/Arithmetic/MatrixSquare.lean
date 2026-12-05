import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite weighted-word square counting, as an exact algebraic identity. -/
namespace RegisterAutomata.MatrixSquare

open scoped BigOperators Kronecker

def Word (A : Type) : Nat → Type
  | 0 => Unit
  | n+1 => A × Word A n

instance wordFintype (A : Type) [Fintype A] : (n : Nat) → Fintype (Word A n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => letI := wordFintype A n; inferInstanceAs (Fintype (A × Word A n))

def wordList {A : Type} : (n : Nat) → Word A n → List A
  | 0, _ => []
  | n+1, w => w.1 :: wordList n w.2

theorem wordList_length {A : Type} (n : Nat) (w : Word A n) :
    (wordList n w).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wordList, ih]

theorem wordList_complete {A : Type} (w : List A) :
    ∃ v : Word A w.length, wordList w.length v = w := by
  induction w with
  | nil => exact ⟨(), rfl⟩
  | cons a w ih =>
      obtain ⟨v,hv⟩ := ih
      exact ⟨(a,v), congrArg (List.cons a) hv⟩

variable {A S : Type} [Fintype A] [Fintype S] [DecidableEq S]

def wordMatrix (δ : A → Matrix S S Int) : (n : Nat) → Word A n → Matrix S S Int
  | 0, _ => 1
  | n+1, w => δ w.1 * wordMatrix δ n w.2

def listMatrix (δ : A → Matrix S S Int) : List A → Matrix S S Int
  | [] => 1
  | a :: w => δ a * listMatrix δ w

omit [Fintype A] in
theorem wordMatrix_eq_listMatrix (δ : A → Matrix S S Int) (n : Nat) (w : Word A n) :
    wordMatrix δ n w = listMatrix δ (wordList n w) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [wordMatrix, wordList, listMatrix, ih]

def squareTransition (δ : A → Matrix S S Int) : Matrix (S × S) (S × S) Int :=
  ∑ a, δ a ⊗ₖ δ a

theorem squarePower (δ : A → Matrix S S Int) (n : Nat) :
    squareTransition δ ^ n =
      ∑ w : Word A n, wordMatrix δ n w ⊗ₖ wordMatrix δ n w := by
  induction n with
  | zero => simp [Word, wordMatrix]
  | succ n ih =>
      rw [pow_succ', ih]
      change (∑ a, δ a ⊗ₖ δ a) *
        (∑ w : Word A n, wordMatrix δ n w ⊗ₖ wordMatrix δ n w) =
        ∑ w : A × Word A n,
          (δ w.1 * wordMatrix δ n w.2) ⊗ₖ (δ w.1 * wordMatrix δ n w.2)
      rw [Finset.sum_mul, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      exact (Matrix.mul_kronecker_mul _ _ _ _).symm

def value (u : Matrix Unit S Int) (v : Matrix S Unit Int) (M : Matrix S S Int) : Int :=
  (u * M * v) () ()

omit [DecidableEq S] in
theorem tensor_value (u : Matrix Unit S Int) (v : Matrix S Unit Int)
    (M : Matrix S S Int) :
    ((u ⊗ₖ u) * (M ⊗ₖ M) * (v ⊗ₖ v)) ((),()) ((),()) = (value u v M)^2 := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp [value, pow_two]

def squareCount (δ : A → Matrix S S Int) (u : Matrix Unit S Int)
    (v : Matrix S Unit Int) (n : Nat) : Int :=
  ((u ⊗ₖ u) * squareTransition δ ^ n * (v ⊗ₖ v)) ((),()) ((),())

theorem squareCount_eq (δ : A → Matrix S S Int) (u : Matrix Unit S Int)
    (v : Matrix S Unit Int) (n : Nat) :
    squareCount δ u v n = ∑ w : Word A n, (value u v (wordMatrix δ n w))^2 := by
  unfold squareCount
  rw [squarePower, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro w _
  exact tensor_value u v _

theorem squareCount_nonneg (δ : A → Matrix S S Int) (u : Matrix Unit S Int)
    (v : Matrix S Unit Int) (n : Nat) : 0 ≤ squareCount δ u v n := by
  rw [squareCount_eq]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem squareCount_zero_iff (δ : A → Matrix S S Int) (u : Matrix Unit S Int)
    (v : Matrix S Unit Int) (n : Nat) :
    squareCount δ u v n = 0 ↔ ∀ w : Word A n, value u v (wordMatrix δ n w) = 0 := by
  rw [squareCount_eq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

def boundedSquareCount (δ : A → Matrix S S Int) (u : Matrix Unit S Int)
    (v : Matrix S Unit Int) (L : Nat) : Int :=
  ∑ n ∈ Finset.range (L+1), squareCount δ u v n

theorem boundedSquareCount_zero_iff (δ : A → Matrix S S Int) (u : Matrix Unit S Int)
    (v : Matrix S Unit Int) (L : Nat) :
    boundedSquareCount δ u v L = 0 ↔
      ∀ n ≤ L, ∀ w : Word A n, value u v (wordMatrix δ n w) = 0 := by
  unfold boundedSquareCount
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun n _ => squareCount_nonneg δ u v n)]
  simp only [Finset.mem_range, Nat.lt_succ_iff, squareCount_zero_iff]

/-- Every finite word up to the stated bound is covered, including the empty
word; the result is not an inference from a tested collection of words. -/
theorem boundedSquareCount_zero_iff_lists (δ : A → Matrix S S Int)
    (u : Matrix Unit S Int) (v : Matrix S Unit Int) (L : Nat) :
    boundedSquareCount δ u v L = 0 ↔
      ∀ w : List A, w.length ≤ L → value u v (listMatrix δ w) = 0 := by
  rw [boundedSquareCount_zero_iff]
  constructor
  · intro h w hw
    obtain ⟨z,hz⟩ := wordList_complete w
    simpa only [wordMatrix_eq_listMatrix, hz] using h w.length hw z
  · intro h n hn w
    rw [wordMatrix_eq_listMatrix]
    exact h (wordList n w) (by simpa only [wordList_length] using hn)

end RegisterAutomata.MatrixSquare
