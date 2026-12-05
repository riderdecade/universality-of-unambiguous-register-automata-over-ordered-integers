import RegisterAutomata.Model.SubtypeRuns
import RegisterAutomata.Dense.DenseWordCheck
import RegisterAutomata.Dense.FiniteMatrixRuns

/-! Exact finite-data restriction of dense unambiguous automata, for words
over a supplied finite rational alphabet. Bottom remains register-only. -/
namespace RegisterAutomata.DenseFinite
open scoped BigOperators
attribute [local instance] Dense.valueLT

def values (F : Finset Rat) : Finset Dense.Value := insert none (F.image some)
abbrev Value (F : Finset Rat) := ↥(values F)
instance valueLT (F : Finset Rat) : LT (Value F) := ⟨fun x y => Dense.valueLT.lt x.val y.val⟩
instance valueDecidableLT (F : Finset Rat) : DecidableLT (Value F) :=
  fun x y => Dense.valueDecidableLT x.val y.val
def bottom (F : Finset Rat) : Value F := ⟨none, by simp [values]⟩
def real {F : Finset Rat} (x : ↥F) : Value F := ⟨some x.val, by simp [values, x.property]⟩
def constants (F : Finset Rat) : Fin 0 → Value F := Fin.elim0

def finiteWord {F : Finset Rat} {a : Nat} (w : List (Letter ↥F a)) : List (Letter (Value F) a) :=
  w.map (mapLetter real)

def rationalWord {F : Finset Rat} {a : Nat} (w : List (Letter ↥F a)) : List (Letter Rat a) :=
  w.map (mapLetter Subtype.val)

theorem word_coe {F : Finset Rat} {a : Nat} (w : List (Letter ↥F a)) :
    (finiteWord w).map (mapLetter Subtype.val) = Dense.inputWord (rationalWord w) := by
  simp only [finiteWord, rationalWord, Dense.inputWord, List.map_map]
  rfl

theorem constants_coe (F : Finset Rat) : Subtype.val ∘ constants F = Dense.noConstants := by
  funext i
  exact Fin.elim0 i

theorem acceptingTrace_map {F : Finset Rat} {a q k : Nat} (M : Automaton a q k 0)
    (w : List (Letter ↥F a)) (tr : List (Configuration (Value F) q k))
    (hr : AcceptingTrace M (constants F) (bottom F) (finiteWord w) tr) :
    Dense.AcceptingTrace M (rationalWord w) (tr.map (mapConfiguration Subtype.val)) := by
  have h := RegisterAutomata.acceptingTrace_map hr Subtype.val Subtype.val_injective (fun _ _ => Iff.rfl)
  simpa only [constants_coe, word_coe, Dense.AcceptingTrace, bottom] using h

theorem acceptingTrace_lift {F : Finset Rat} {a q k : Nat} (M : Automaton a q k 0)
    (hu : Dense.Unambiguous M) (w : List (Letter ↥F a))
    (tr : List (Configuration Dense.Value q k)) (hr : Dense.AcceptingTrace M (rationalWord w) tr) :
    ∃ tr', AcceptingTrace M (constants F) (bottom F) (finiteWord w) tr' ∧
      tr'.map (mapConfiguration Subtype.val) = tr := by
  have ht : ∀ s ∈ tr, ∀ i, s.2 i ∈ values F := by
    intro s hs i
    rcases Dense.acceptingTrace_anchored hu hr s hs i with hb | ⟨x,hx,hv⟩
    · simp [hb, values]
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      simp [hv, values, mapLetter, y.2.property]
  apply SubtypeRuns.lift_accepting_trace M (constants F) (bottom F) (finiteWord w) tr
  · simpa only [constants_coe, word_coe, Dense.AcceptingTrace, bottom] using hr
  · exact ht

theorem accepts_iff {F : Finset Rat} {a q k : Nat} (M : Automaton a q k 0)
    (hu : Dense.Unambiguous M) (w : List (Letter ↥F a)) :
    Accepts M (constants F) (bottom F) (finiteWord w) ↔ Dense.Accepts M (rationalWord w) := by
  constructor
  · rintro ⟨tr,hr⟩
    exact ⟨_, acceptingTrace_map M w tr hr⟩
  · rintro ⟨tr,hr⟩
    obtain ⟨tr',hr',_⟩ := acceptingTrace_lift M hu w tr hr
    exact ⟨tr',hr'⟩

theorem trace_unique {F : Finset Rat} {a q k : Nat} (M : Automaton a q k 0)
    (hu : Dense.Unambiguous M) (w : List (Letter ↥F a))
    (tr₁ tr₂ : List (Configuration (Value F) q k))
    (h₁ : AcceptingTrace M (constants F) (bottom F) (finiteWord w) tr₁)
    (h₂ : AcceptingTrace M (constants F) (bottom F) (finiteWord w) tr₂) : tr₁ = tr₂ := by
  apply SubtypeRuns.map_trace_injective
  exact hu (rationalWord w) _ _ (acceptingTrace_map M w tr₁ h₁) (acceptingTrace_map M w tr₂ h₂)

def count {F : Finset Rat} {a q k : Nat} (M : Automaton a q k 0) (w : List (Letter ↥F a)) : Int :=
  FiniteMatrixRuns.count (FiniteMatrixRuns.checkedStep M (constants F))
    (fun s => M.final s.1) (M.initial, fun _ => bottom F) (finiteWord w)

theorem count_nonneg {F : Finset Rat} {a q k : Nat} (M : Automaton a q k 0)
    (w : List (Letter ↥F a)) : 0 ≤ count M w := FiniteMatrixRuns.count_nonneg _ _ _ _

theorem count_pos_iff {F : Finset Rat} {a q k : Nat} (M : Automaton a q k 0)
    (hu : Dense.Unambiguous M) (w : List (Letter ↥F a)) :
    0 < count M w ↔ Dense.Accepts M (rationalWord w) := by
  rw [← accepts_iff M hu w]
  unfold count
  rw [FiniteMatrixRuns.count_pos_iff]
  simp only [FiniteMatrixRuns.trace_iff_run, Accepts, AcceptingTrace]

theorem count_one_iff {F : Finset Rat} {a q k : Nat} (M : Automaton a q k 0)
    (hu : Dense.Unambiguous M) (w : List (Letter ↥F a)) :
    count M w = 1 ↔ Dense.Accepts M (rationalWord w) := by
  constructor
  · intro h
    exact (count_pos_iff M hu w).mp (by rw [h]; exact zero_lt_one)
  · intro h
    obtain ⟨tr, last, hr, hf⟩ := (accepts_iff M hu w).mpr h
    apply FiniteMatrixRuns.count_eq_one_of_unique
    · exact ⟨tr, last, (FiniteMatrixRuns.trace_iff_run ..).mpr hr, hf⟩
    · intro tr₁ last₁ tr₂ last₂ h₁ hf₁ h₂ hf₂
      exact trace_unique M hu w tr₁ tr₂ ⟨last₁, (FiniteMatrixRuns.trace_iff_run ..).mp h₁, hf₁⟩
        ⟨last₂, (FiniteMatrixRuns.trace_iff_run ..).mp h₂, hf₂⟩

theorem count_zero_or_one {F : Finset Rat} {a q k : Nat} (M : Automaton a q k 0)
    (hu : Dense.Unambiguous M) (w : List (Letter ↥F a)) : count M w = 0 ∨ count M w = 1 := by
  by_cases h : Dense.Accepts M (rationalWord w)
  · exact Or.inr ((count_one_iff M hu w).mpr h)
  · exact Or.inl (le_antisymm (le_of_not_gt (fun hp => h ((count_pos_iff M hu w).mp hp)))
      (count_nonneg M w))

end RegisterAutomata.DenseFinite
