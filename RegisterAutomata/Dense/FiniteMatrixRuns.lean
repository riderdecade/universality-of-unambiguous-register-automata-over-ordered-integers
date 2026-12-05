import RegisterAutomata.Arithmetic.MatrixSquare
import RegisterAutomata.Model.GuardCheck
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-! Exact matrix/run correspondence over a finite state carrier. The final
instantiation uses the actual register-automaton guard and full trace semantics.
This does not itself justify restricting an infinite data domain. -/
namespace RegisterAutomata.FiniteMatrixRuns
open scoped BigOperators

variable {A S : Type} [Fintype S] [DecidableEq S]

def transition (step : S → A → S → Bool) (a : A) : Matrix S S Int :=
  fun s t => if step s a t then 1 else 0

def finalVector (final : S → Bool) : Matrix S Unit Int :=
  fun s _ => if final s then 1 else 0

def initialVector (s : S) : Matrix Unit S Int :=
  fun _ t => if t = s then 1 else 0

def count (step : S → A → S → Bool) (final : S → Bool) : S → List A → Int
  | s, [] => if final s then 1 else 0
  | s, a :: w => ∑ t, if step s a t then count step final t w else 0

omit [DecidableEq S] in
theorem count_nonneg (step : S → A → S → Bool) (final : S → Bool)
    (s : S) (w : List A) : 0 ≤ count step final s w := by
  induction w generalizing s with
  | nil => simp only [count]; split <;> norm_num
  | cons a w ih =>
      apply Finset.sum_nonneg
      intro t _
      split
      · exact ih t
      · exact le_refl 0

theorem matrix_count (step : S → A → S → Bool) (final : S → Bool)
    (s : S) (w : List A) :
    (MatrixSquare.listMatrix (transition step) w * finalVector final) s () =
      count step final s w := by
  induction w generalizing s with
  | nil => simp [MatrixSquare.listMatrix, count, finalVector]
  | cons a w ih =>
      rw [MatrixSquare.listMatrix, Matrix.mul_assoc, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro t _
      rw [ih]
      simp only [transition]
      split <;> simp_all

theorem value_count (step : S → A → S → Bool) (final : S → Bool)
    (s : S) (w : List A) :
    MatrixSquare.value (initialVector s) (finalVector final)
      (MatrixSquare.listMatrix (transition step) w) = count step final s w := by
  unfold MatrixSquare.value
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp [initialVector, matrix_count]

inductive Trace (step : S → A → S → Bool) : S → List A → List S → S → Prop
  | nil (s) : Trace step s [] [] s
  | cons {s t last a w tr} : step s a t = true → Trace step t w tr last →
      Trace step s (a :: w) (t :: tr) last

omit [DecidableEq S] in
theorem count_pos_iff (step : S → A → S → Bool) (final : S → Bool)
    (s : S) (w : List A) :
    0 < count step final s w ↔
      ∃ tr last, Trace step s w tr last ∧ final last = true := by
  induction w generalizing s with
  | nil =>
      constructor
      · intro h
        have hf : final s = true := by
          by_contra hn
          simp [count, hn] at h
        exact ⟨[], s, .nil _, hf⟩
      · rintro ⟨tr, last, hr, hf⟩
        cases hr
        simp [count, hf]
  | cons a w ih =>
      have hn (t : S) : 0 ≤ (if step s a t then count step final t w else 0) := by
        split
        · exact count_nonneg step final t w
        · exact le_refl 0
      rw [count, Finset.sum_pos_iff_of_nonneg (fun t _ => hn t)]
      constructor
      · rintro ⟨t, _, ht⟩
        have hs : step s a t = true := by
          by_contra h
          simp [h] at ht
        rw [if_pos hs] at ht
        obtain ⟨tr, last, hr, hf⟩ := (ih t).mp ht
        exact ⟨t :: tr, last, .cons hs hr, hf⟩
      · rintro ⟨tr, last, hr, hf⟩
        cases hr with
        | @cons _ t _ _ _ tr hs hr =>
            exact ⟨t, Finset.mem_univ _, by
              rw [if_pos hs]
              exact (ih t).mpr ⟨tr, last, hr, hf⟩⟩

omit [DecidableEq S] in
theorem count_eq_one_of_unique (step : S → A → S → Bool) (final : S → Bool)
    (s : S) (w : List A)
    (ha : ∃ tr last, Trace step s w tr last ∧ final last = true)
    (hu : ∀ tr₁ last₁ tr₂ last₂,
      Trace step s w tr₁ last₁ → final last₁ = true →
      Trace step s w tr₂ last₂ → final last₂ = true → tr₁ = tr₂) :
    count step final s w = 1 := by
  induction w generalizing s with
  | nil =>
      obtain ⟨tr, last, hr, hf⟩ := ha
      cases hr
      simp [count, hf]
  | cons a w ih =>
      obtain ⟨tr, last, hr, hf⟩ := ha
      cases hr with
      | @cons _ t _ _ _ tr hs hr =>
          have htail : count step final t w = 1 := ih t ⟨tr, last, hr, hf⟩ (by
            intro tr₁ last₁ tr₂ last₂ h₁ hf₁ h₂ hf₂
            exact (List.cons.inj (hu (t :: tr₁) last₁ (t :: tr₂) last₂
              (.cons hs h₁) hf₁ (.cons hs h₂) hf₂)).2)
          rw [count, Finset.sum_eq_single t]
          · simp [hs, htail]
          · intro b _ hb
            by_cases hbs : step s a b = true
            · rw [if_pos hbs]
              have hn := count_nonneg step final b w
              have hnp : ¬ 0 < count step final b w := by
                intro hp
                obtain ⟨tr', last', hr', hf'⟩ := (count_pos_iff step final b w).mp hp
                exact hb (List.cons.inj (hu (b :: tr') last' (t :: tr) last
                  (.cons hbs hr') hf' (.cons hs hr) hf)).1
              exact le_antisymm (le_of_not_gt hnp) hn
            · simp [hbs]
          · simp

section RegisterAutomata
variable {D : Type} [LT D] [Fintype D] [DecidableEq D] [DecidableLT D]
    {a q k c : Nat}

def checkedStep (M : Automaton a q k c) (constants : Fin c → D)
    (s : Configuration D q k) (x : Letter D a) (t : Configuration D q k) : Bool :=
  (M.guard s.1 x.1 t.1).check constants x.2 s.2 t.2

omit [Fintype D] in
theorem trace_iff_run (M : Automaton a q k c) (constants : Fin c → D)
    (s last : Configuration D q k) (w : List (Letter D a))
    (tr : List (Configuration D q k)) :
    Trace (checkedStep M constants) s w tr last ↔ Run M constants s w tr last := by
  constructor
  · intro h
    induction h with
    | nil s => exact .nil _
    | cons hs hr ih => exact .cons ((Guard.check_eq_true_iff ..).mp hs) ih
  · intro h
    induction h with
    | nil s => exact .nil _
    | cons hs hr ih => exact .cons ((Guard.check_eq_true_iff ..).mpr hs) ih

theorem value_pos_iff_accepts (M : Automaton a q k c) (constants : Fin c → D)
    (initialValue : D) (w : List (Letter D a)) :
    0 < MatrixSquare.value (initialVector (M.initial, fun _ => initialValue))
      (finalVector (fun s : Configuration D q k => M.final s.1))
      (MatrixSquare.listMatrix (transition (checkedStep M constants)) w) ↔
        Accepts M constants initialValue w := by
  rw [value_count, count_pos_iff]
  simp only [trace_iff_run, Accepts, AcceptingTrace]

theorem count_eq_one_iff_accepts (M : Automaton a q k c) (constants : Fin c → D)
    (initialValue : D) (hu : Unambiguous M constants initialValue)
    (w : List (Letter D a)) :
    count (checkedStep M constants) (fun s => M.final s.1)
      (M.initial, fun _ => initialValue) w = 1 ↔ Accepts M constants initialValue w := by
  constructor
  · intro h
    rw [← value_pos_iff_accepts, value_count, h]
    exact zero_lt_one
  · rintro ⟨tr, last, hr, hf⟩
    apply count_eq_one_of_unique
    · exact ⟨tr, last, (trace_iff_run ..).mpr hr, hf⟩
    · intro tr₁ last₁ tr₂ last₂ h₁ hf₁ h₂ hf₂
      exact hu w tr₁ tr₂ ⟨last₁, (trace_iff_run ..).mp h₁, hf₁⟩
        ⟨last₂, (trace_iff_run ..).mp h₂, hf₂⟩

theorem count_zero_or_one (M : Automaton a q k c) (constants : Fin c → D)
    (initialValue : D) (hu : Unambiguous M constants initialValue)
    (w : List (Letter D a)) :
    count (checkedStep M constants) (fun s => M.final s.1)
      (M.initial, fun _ => initialValue) w = 0 ∨
    count (checkedStep M constants) (fun s => M.final s.1)
      (M.initial, fun _ => initialValue) w = 1 := by
  by_cases h : Accepts M constants initialValue w
  · exact Or.inr ((count_eq_one_iff_accepts M constants initialValue hu w).mpr h)
  · apply Or.inl
    have hn := count_nonneg (checkedStep M constants) (fun s => M.final s.1)
      (M.initial, fun _ => initialValue) w
    have hnp : ¬ 0 < count (checkedStep M constants) (fun s => M.final s.1)
        (M.initial, fun _ => initialValue) w := by
      rw [← value_count, value_pos_iff_accepts]
      exact h
    exact le_antisymm (le_of_not_gt hnp) hn

end RegisterAutomata
end RegisterAutomata.FiniteMatrixRuns
