import RegisterAutomata.Dense.DenseFinite
import RegisterAutomata.Arithmetic.MatrixPair
import RegisterAutomata.Dense.DenseEquivalence

/-! Dense-language equivalence reduces to the zero value of one explicit
finite integer matrix square sum. No whole-word enumeration is used as a
correctness assumption. -/
namespace RegisterAutomata.DenseMatrix
attribute [local instance] Dense.valueLT

variable {a q₁ q₂ k₁ k₂ : Nat}

def transition (F : Finset Rat) (M₁ : Automaton a q₁ k₁ 0) (M₂ : Automaton a q₂ k₂ 0) :=
  fun x : Letter ↥F a => MatrixPair.pairTransition M₁ M₂
    (DenseFinite.constants F) (DenseFinite.constants F) (mapLetter DenseFinite.real x)

def initial (F : Finset Rat) (M₁ : Automaton a q₁ k₁ 0) (M₂ : Automaton a q₂ k₂ 0) :=
  MatrixPair.pairInitial M₁ M₂ (DenseFinite.bottom F) (DenseFinite.bottom F)

def final (F : Finset Rat) (M₁ : Automaton a q₁ k₁ 0) (M₂ : Automaton a q₂ k₂ 0) :
    Matrix (Configuration (DenseFinite.Value F) q₁ k₁ ⊕
      Configuration (DenseFinite.Value F) q₂ k₂) Unit Int := MatrixPair.pairFinal M₁ M₂

theorem list_matrix_map {X Y S : Type} [Fintype S] [DecidableEq S]
    (δ : Y → Matrix S S Int) (f : X → Y) (w : List X) :
    MatrixSquare.listMatrix (fun x => δ (f x)) w = MatrixSquare.listMatrix δ (w.map f) := by
  induction w with
  | nil => rfl
  | cons x w ih => simp only [List.map_cons, MatrixSquare.listMatrix, ih]

theorem value_count (F : Finset Rat) (M₁ : Automaton a q₁ k₁ 0) (M₂ : Automaton a q₂ k₂ 0)
    (w : List (Letter ↥F a)) :
    MatrixSquare.value (initial F M₁ M₂) (final F M₁ M₂)
      (MatrixSquare.listMatrix (transition F M₁ M₂) w) =
      DenseFinite.count M₁ w - DenseFinite.count M₂ w := by
  unfold transition initial final
  rw [list_matrix_map, MatrixPair.pair_value_count]
  rfl

theorem value_zero_iff (F : Finset Rat) (M₁ : Automaton a q₁ k₁ 0) (M₂ : Automaton a q₂ k₂ 0)
    (h₁ : Dense.Unambiguous M₁) (h₂ : Dense.Unambiguous M₂) (w : List (Letter ↥F a)) :
    MatrixSquare.value (initial F M₁ M₂) (final F M₁ M₂)
      (MatrixSquare.listMatrix (transition F M₁ M₂) w) = 0 ↔
      (Dense.Accepts M₁ (DenseFinite.rationalWord w) ↔ Dense.Accepts M₂ (DenseFinite.rationalWord w)) := by
  rw [value_count, sub_eq_zero, ← DenseFinite.count_one_iff M₁ h₁,
    ← DenseFinite.count_one_iff M₂ h₂]
  rcases DenseFinite.count_zero_or_one M₁ h₁ w with ha | ha <;>
    rcases DenseFinite.count_zero_or_one M₂ h₂ w with hb | hb <;> simp [ha,hb]

def square (F : Finset Rat) (M₁ : Automaton a q₁ k₁ 0) (M₂ : Automaton a q₂ k₂ 0) (L : Nat) : Int :=
  MatrixSquare.boundedSquareCount (transition F M₁ M₂) (initial F M₁ M₂) (final F M₁ M₂) L

theorem square_zero_iff_finite (F : Finset Rat) (M₁ : Automaton a q₁ k₁ 0) (M₂ : Automaton a q₂ k₂ 0)
    (h₁ : Dense.Unambiguous M₁) (h₂ : Dense.Unambiguous M₂) (L : Nat) :
    square F M₁ M₂ L = 0 ↔ ∀ w : List (Letter ↥F a), w.length ≤ L →
      (Dense.Accepts M₁ (DenseFinite.rationalWord w) ↔ Dense.Accepts M₂ (DenseFinite.rationalWord w)) := by
  rw [square, MatrixSquare.boundedSquareCount_zero_iff_lists]
  simp only [value_zero_iff F M₁ M₂ h₁ h₂]

def representatives (L : Nat) : Finset Rat := (Finset.range L).image (fun n => ((n+1 : Nat) : Rat))

def indexValue {L : Nat} (i : Fin L) : ↥(representatives L) :=
  ⟨(i.val+1 : Nat), Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩⟩

def indexWord {L : Nat} (w : List (Fin a × Fin L)) : List (Letter ↥(representatives L) a) :=
  w.map (mapLetter indexValue)

theorem rational_indexWord {L : Nat} (w : List (Fin a × Fin L)) :
    DenseFinite.rationalWord (indexWord w) = Dense.expandWord w := by
  simp only [DenseFinite.rationalWord, indexWord, Dense.expandWord, List.map_map]
  rfl

theorem square_zero_iff_bounded (M₁ : Automaton a q₁ k₁ 0) (M₂ : Automaton a q₂ k₂ 0)
    (h₁ : Dense.Unambiguous M₁) (h₂ : Dense.Unambiguous M₂) (L : Nat) :
    square (representatives L) M₁ M₂ L = 0 ↔
      ∀ w : List (Letter Rat a), w.length ≤ L → (Dense.Accepts M₁ w ↔ Dense.Accepts M₂ w) := by
  rw [square_zero_iff_finite _ M₁ M₂ h₁ h₂]
  constructor
  · intro h w hw
    obtain ⟨e, he⟩ := Dense.word_representatives w hw
    obtain ⟨v, hv, hlen⟩ := Dense.indexed_representative w e he
    have hc := h (indexWord v) (by simpa only [indexWord, List.length_map, hlen] using hw)
    rw [rational_indexWord, hv] at hc
    exact (Dense.accepts_map_iff M₁ w e).symm.trans (hc.trans (Dense.accepts_map_iff M₂ w e))
  · intro h w hw
    exact h (DenseFinite.rationalWord w) (by simpa only [DenseFinite.rationalWord, List.length_map] using hw)

/-- Full dense equivalence, with the proved short-witness bound substituted.
The finite alphabet is exactly the rationals 1,...,L and register data also
includes bottom. Different register counts use disjoint actual carriers. -/
theorem square_zero_iff_equivalent (M₁ : Automaton a q₁ k₁ 0) (M₂ : Automaton a q₂ k₂ 0)
    (h₁ : Dense.Unambiguous M₁) (h₂ : Dense.Unambiguous M₂) :
    square (representatives (Dense.equivalenceBound q₁ k₁ q₂ k₂)) M₁ M₂
      (Dense.equivalenceBound q₁ k₁ q₂ k₂) = 0 ↔ Dense.Equivalent M₁ M₂ := by
  rw [square_zero_iff_bounded M₁ M₂ h₁ h₂]
  constructor
  · intro h w
    by_contra hn
    obtain ⟨v, hv, hbad⟩ := Dense.short_distinguishing_word M₁ M₂ h₁ h₂ w hn
    exact hbad (h v hv)
  · intro h w _
    exact h w

end RegisterAutomata.DenseMatrix
