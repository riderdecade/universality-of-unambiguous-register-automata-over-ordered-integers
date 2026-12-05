import RegisterAutomata.Dense.DenseMatrix
import RegisterAutomata.Arithmetic.ModularZero

/-! Explicit integer magnitude bounds, including an empty finite alphabet.
The resulting H is an arithmetic bound, not a proved machine-space bound. -/
namespace RegisterAutomata.MatrixBound
open scoped BigOperators

theorem card_word (A : Type) [Fintype A] (n : Nat) :
    Fintype.card (MatrixSquare.Word A n) = Fintype.card A ^ n := by
  induction n with
  | zero => simp [MatrixSquare.Word]
  | succ n ih =>
      change Fintype.card (A × MatrixSquare.Word A n) = _
      rw [Fintype.card_prod, ih, pow_succ]
      exact Nat.mul_comm _ _

theorem geometric_le (m L : Nat) :
    ∑ n ∈ Finset.range (L+1), m^n ≤ (m+1)^L := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Finset.sum_range_succ, pow_succ, pow_succ]
      have hp : m^L ≤ (m+1)^L := Nat.pow_le_pow_left (by omega) L
      nlinarith

def height (m L : Nat) : Nat := (L+1)*(m+2)

theorem geometric_lt_power (m L : Nat) :
    ∑ n ∈ Finset.range (L+1), m^n < 2^(height m L) := by
  have hb : m+1 ≤ 2^(m+2) := by
    have h : m+2 < 2^(m+2) := Nat.lt_two_pow_self
    omega
  apply lt_of_le_of_lt (geometric_le m L)
  calc
    (m+1)^L ≤ (2^(m+2))^L := Nat.pow_le_pow_left hb L
    _ = 2^((m+2)*L) := (pow_mul _ _ _).symm
    _ < 2^(height m L) := by
      apply Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat))
      unfold height
      nlinarith

variable {A S : Type} [Fintype A] [Fintype S] [DecidableEq S]

theorem square_count_le (δ : A → Matrix S S Int) (u : Matrix Unit S Int)
    (v : Matrix S Unit Int)
    (h : ∀ w : List A, (MatrixSquare.value u v (MatrixSquare.listMatrix δ w))^2 ≤ 1)
    (n : Nat) : MatrixSquare.squareCount δ u v n ≤ (Fintype.card A : Int)^n := by
  rw [MatrixSquare.squareCount_eq]
  calc
    _ ≤ ∑ _w : MatrixSquare.Word A n, (1 : Int) := by
      apply Finset.sum_le_sum
      intro w _
      simpa only [MatrixSquare.wordMatrix_eq_listMatrix] using h (MatrixSquare.wordList n w)
    _ = (Fintype.card A : Int)^n := by simp [card_word]

theorem square_bounds (δ : A → Matrix S S Int) (u : Matrix Unit S Int)
    (v : Matrix S Unit Int)
    (h : ∀ w : List A, (MatrixSquare.value u v (MatrixSquare.listMatrix δ w))^2 ≤ 1)
    (L : Nat) : 0 ≤ MatrixSquare.boundedSquareCount δ u v L ∧
      MatrixSquare.boundedSquareCount δ u v L < (2 : Int)^(height (Fintype.card A) L) := by
  constructor
  · exact Finset.sum_nonneg (fun n _ => MatrixSquare.squareCount_nonneg δ u v n)
  · have hle : MatrixSquare.boundedSquareCount δ u v L ≤
        ∑ n ∈ Finset.range (L+1), (Fintype.card A : Int)^n :=
      Finset.sum_le_sum (fun n _ => square_count_le δ u v h n)
    apply lt_of_le_of_lt hle
    exact_mod_cast geometric_lt_power (Fintype.card A) L

end RegisterAutomata.MatrixBound

namespace RegisterAutomata.DenseMatrix
attribute [local instance] Dense.valueLT
variable {a q₁ q₂ k₁ k₂ : Nat}

theorem value_square_le_one (F : Finset Rat) (M₁ : Automaton a q₁ k₁ 0) (M₂ : Automaton a q₂ k₂ 0)
    (h₁ : Dense.Unambiguous M₁) (h₂ : Dense.Unambiguous M₂) (w : List (Letter ↥F a)) :
    (MatrixSquare.value (initial F M₁ M₂) (final F M₁ M₂)
      (MatrixSquare.listMatrix (transition F M₁ M₂) w))^2 ≤ 1 := by
  rw [value_count]
  rcases DenseFinite.count_zero_or_one M₁ h₁ w with ha | ha <;>
    rcases DenseFinite.count_zero_or_one M₂ h₂ w with hb | hb <;> simp [ha,hb]

def squareHeight (F : Finset Rat) (a L : Nat) : Nat := MatrixBound.height (a * F.card) L

theorem square_bounds (F : Finset Rat) (M₁ : Automaton a q₁ k₁ 0) (M₂ : Automaton a q₂ k₂ 0)
    (h₁ : Dense.Unambiguous M₁) (h₂ : Dense.Unambiguous M₂) (L : Nat) :
    0 ≤ square F M₁ M₂ L ∧ square F M₁ M₂ L < (2 : Int)^(squareHeight F a L) := by
  have h := MatrixBound.square_bounds (transition F M₁ M₂) (initial F M₁ M₂) (final F M₁ M₂)
    (value_square_le_one F M₁ M₂ h₁ h₂) L
  simpa only [square, squareHeight, Letter, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using h

/-- All moduli, including composite ones, suffice for exact equivalence. -/
theorem equivalent_iff_moduli (M₁ : Automaton a q₁ k₁ 0) (M₂ : Automaton a q₂ k₂ 0)
    (h₁ : Dense.Unambiguous M₁) (h₂ : Dense.Unambiguous M₂) :
    let L := Dense.equivalenceBound q₁ k₁ q₂ k₂
    let F := representatives L
    Dense.Equivalent M₁ M₂ ↔ ∀ m : Nat, 1 ≤ m → m ≤ 4*(squareHeight F a L+1) →
      square F M₁ M₂ L % (m : Int) = 0 := by
  dsimp only
  rw [← square_zero_iff_equivalent M₁ M₂ h₁ h₂]
  exact ModularZero.integer_zero_iff_all_mod _ _
    (square_bounds _ M₁ M₂ h₁ h₂ _).1 (square_bounds _ M₁ M₂ h₁ h₂ _).2

end RegisterAutomata.DenseMatrix
