import RegisterAutomata.Dense.FiniteMatrixRuns
import Mathlib.Data.Matrix.Block

/-! A signed direct sum keeps the two actual finite configuration carriers
separate, even when the automata have different register counts. -/
namespace RegisterAutomata.MatrixPair
open scoped BigOperators

variable {A S T : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

def transition (δ₁ : A → Matrix S S Int) (δ₂ : A → Matrix T T Int)
    (a : A) : Matrix (S ⊕ T) (S ⊕ T) Int := Matrix.fromBlocks (δ₁ a) 0 0 (δ₂ a)

def row (u₁ : Matrix Unit S Int) (u₂ : Matrix Unit T Int) : Matrix Unit (S ⊕ T) Int :=
  fun i => Sum.elim (u₁ i) (u₂ i)

def column (v₁ : Matrix S Unit Int) (v₂ : Matrix T Unit Int) : Matrix (S ⊕ T) Unit Int :=
  Sum.elim v₁ v₂

theorem listMatrix (δ₁ : A → Matrix S S Int) (δ₂ : A → Matrix T T Int) (w : List A) :
    MatrixSquare.listMatrix (transition δ₁ δ₂) w =
      Matrix.fromBlocks (MatrixSquare.listMatrix δ₁ w) 0 0 (MatrixSquare.listMatrix δ₂ w) := by
  induction w with
  | nil => simp [MatrixSquare.listMatrix]
  | cons a w ih => simp [MatrixSquare.listMatrix, transition, ih, Matrix.fromBlocks_multiply]

omit [DecidableEq S] [DecidableEq T] in
theorem row_mul_blocks (u₁ : Matrix Unit S Int) (u₂ : Matrix Unit T Int)
    (M₁ : Matrix S S Int) (M₂ : Matrix T T Int) :
    row u₁ u₂ * Matrix.fromBlocks M₁ 0 0 M₂ = row (u₁ * M₁) (u₂ * M₂) := by
  ext i j
  cases j <;> simp [row, Matrix.mul_apply, Fintype.sum_sum_type]

omit [DecidableEq S] [DecidableEq T] in
theorem row_mul_column (u₁ : Matrix Unit S Int) (u₂ : Matrix Unit T Int)
    (v₁ : Matrix S Unit Int) (v₂ : Matrix T Unit Int) :
    row u₁ u₂ * column v₁ v₂ = u₁ * v₁ + u₂ * v₂ := by
  ext i j
  simp [row, column, Matrix.mul_apply, Fintype.sum_sum_type]

omit [DecidableEq S] [DecidableEq T] in
theorem value_blocks (u₁ : Matrix Unit S Int) (u₂ : Matrix Unit T Int)
    (v₁ : Matrix S Unit Int) (v₂ : Matrix T Unit Int)
    (M₁ : Matrix S S Int) (M₂ : Matrix T T Int) :
    MatrixSquare.value (row u₁ u₂) (column v₁ (-v₂)) (Matrix.fromBlocks M₁ 0 0 M₂) =
      MatrixSquare.value u₁ v₁ M₁ - MatrixSquare.value u₂ v₂ M₂ := by
  unfold MatrixSquare.value
  rw [row_mul_blocks, row_mul_column]
  simp [Matrix.mul_neg, sub_eq_add_neg]

theorem value_list (δ₁ : A → Matrix S S Int) (δ₂ : A → Matrix T T Int)
    (u₁ : Matrix Unit S Int) (u₂ : Matrix Unit T Int)
    (v₁ : Matrix S Unit Int) (v₂ : Matrix T Unit Int) (w : List A) :
    MatrixSquare.value (row u₁ u₂) (column v₁ (-v₂))
      (MatrixSquare.listMatrix (transition δ₁ δ₂) w) =
      MatrixSquare.value u₁ v₁ (MatrixSquare.listMatrix δ₁ w) -
      MatrixSquare.value u₂ v₂ (MatrixSquare.listMatrix δ₂ w) := by
  rw [listMatrix, value_blocks]

section RegisterAutomata
variable {D : Type} [LT D] [Fintype D] [DecidableEq D] [DecidableLT D]
    {a q₁ q₂ k₁ k₂ c₁ c₂ : Nat}

open FiniteMatrixRuns

def pairTransition (M₁ : Automaton a q₁ k₁ c₁) (M₂ : Automaton a q₂ k₂ c₂)
    (cs₁ : Fin c₁ → D) (cs₂ : Fin c₂ → D) :=
  transition (FiniteMatrixRuns.transition (checkedStep M₁ cs₁))
    (FiniteMatrixRuns.transition (checkedStep M₂ cs₂))

def pairInitial (M₁ : Automaton a q₁ k₁ c₁) (M₂ : Automaton a q₂ k₂ c₂)
    (init₁ init₂ : D) :=
  row (initialVector (M₁.initial, fun _ : Fin k₁ => init₁))
    (initialVector (M₂.initial, fun _ : Fin k₂ => init₂))

def pairFinal (M₁ : Automaton a q₁ k₁ c₁) (M₂ : Automaton a q₂ k₂ c₂) :
    Matrix (Configuration D q₁ k₁ ⊕ Configuration D q₂ k₂) Unit Int :=
  column (finalVector (fun s => M₁.final s.1)) (-finalVector (fun s => M₂.final s.1))

theorem pair_value_count (M₁ : Automaton a q₁ k₁ c₁) (M₂ : Automaton a q₂ k₂ c₂)
    (cs₁ : Fin c₁ → D) (cs₂ : Fin c₂ → D) (init₁ init₂ : D) (w : List (Letter D a)) :
    MatrixSquare.value (pairInitial M₁ M₂ init₁ init₂) (pairFinal M₁ M₂)
      (MatrixSquare.listMatrix (pairTransition M₁ M₂ cs₁ cs₂) w) =
      count (checkedStep M₁ cs₁) (fun s => M₁.final s.1) (M₁.initial, fun _ => init₁) w -
      count (checkedStep M₂ cs₂) (fun s => M₂.final s.1) (M₂.initial, fun _ => init₂) w := by
  unfold pairInitial pairFinal pairTransition
  rw [value_list, value_count, value_count]

theorem pair_value_zero_iff (M₁ : Automaton a q₁ k₁ c₁) (M₂ : Automaton a q₂ k₂ c₂)
    (cs₁ : Fin c₁ → D) (cs₂ : Fin c₂ → D) (init₁ init₂ : D)
    (hu₁ : Unambiguous M₁ cs₁ init₁) (hu₂ : Unambiguous M₂ cs₂ init₂)
    (w : List (Letter D a)) :
    MatrixSquare.value (pairInitial M₁ M₂ init₁ init₂) (pairFinal M₁ M₂)
      (MatrixSquare.listMatrix (pairTransition M₁ M₂ cs₁ cs₂) w) = 0 ↔
      (Accepts M₁ cs₁ init₁ w ↔ Accepts M₂ cs₂ init₂ w) := by
  rw [pair_value_count, sub_eq_zero]
  have h₁ := count_zero_or_one M₁ cs₁ init₁ hu₁ w
  have h₂ := count_zero_or_one M₂ cs₂ init₂ hu₂ w
  rw [← count_eq_one_iff_accepts M₁ cs₁ init₁ hu₁,
      ← count_eq_one_iff_accepts M₂ cs₂ init₂ hu₂]
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> simp [h₁,h₂]

theorem bounded_square_zero_iff (M₁ : Automaton a q₁ k₁ c₁) (M₂ : Automaton a q₂ k₂ c₂)
    (cs₁ : Fin c₁ → D) (cs₂ : Fin c₂ → D) (init₁ init₂ : D)
    (hu₁ : Unambiguous M₁ cs₁ init₁) (hu₂ : Unambiguous M₂ cs₂ init₂) (L : Nat) :
    MatrixSquare.boundedSquareCount (pairTransition M₁ M₂ cs₁ cs₂)
      (pairInitial M₁ M₂ init₁ init₂) (pairFinal M₁ M₂) L = 0 ↔
      ∀ w : List (Letter D a), w.length ≤ L →
        (Accepts M₁ cs₁ init₁ w ↔ Accepts M₂ cs₂ init₂ w) := by
  rw [MatrixSquare.boundedSquareCount_zero_iff_lists]
  simp only [pair_value_zero_iff M₁ M₂ cs₁ cs₂ init₁ init₂ hu₁ hu₂]

end RegisterAutomata
end RegisterAutomata.MatrixPair
