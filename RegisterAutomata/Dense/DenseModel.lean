import RegisterAutomata.Model.Lemmas
import RegisterAutomata.Model.Symmetry
import RegisterAutomata.Reduction.CoreOrder

namespace RegisterAutomata.Dense

abbrev Value := Option Rat

/-- The literature bottom is incomparable with every atom, including itself.
This deliberately is not the standard linear order on Option Rat. -/
abbrev valueLT : LT Value where
  lt x y := match x, y with
    | some a, some b => a < b
    | _, _ => False

attribute [local instance] valueLT

theorem not_none_lt (x : Value) : ¬(none < x) := by
  cases x <;> exact id

theorem not_lt_none (x : Value) : ¬(x < none) := by
  cases x <;> exact id

theorem some_lt_some_iff (x y : Rat) : (some x : Value) < some y ↔ x < y := Iff.rfl

def noConstants : Fin 0 → Value := Fin.elim0

def inputWord {a : Nat} (word : List (Letter Rat a)) : List (Letter Value a) :=
  word.map (mapLetter Option.some)

/-- Input atoms are rational; bottom is allowed only inside register valuations. -/
def AcceptingTrace {a q k : Nat} (A : Automaton a q k 0)
    (word : List (Letter Rat a)) (trace : List (Configuration Value q k)) : Prop :=
  RegisterAutomata.AcceptingTrace A noConstants none (inputWord word) trace

def Accepts {a q k : Nat} (A : Automaton a q k 0) (word : List (Letter Rat a)) : Prop :=
  ∃ trace, AcceptingTrace A word trace

def Unambiguous {a q k : Nat} (A : Automaton a q k 0) : Prop :=
  ∀ word trace₁ trace₂, AcceptingTrace A word trace₁ →
    AcceptingTrace A word trace₂ → trace₁ = trace₂

def Equivalent {a q₁ q₂ k₁ k₂ : Nat} (A : Automaton a q₁ k₁ 0)
    (B : Automaton a q₂ k₂ 0) : Prop :=
  ∀ word, Accepts A word ↔ Accepts B word

def mapValue (e : Rat ≃o Rat) : Value → Value := Option.map e

@[simp] theorem mapValue_none (e : Rat ≃o Rat) : mapValue e none = none := rfl

@[simp] theorem mapValue_some (e : Rat ≃o Rat) (x : Rat) :
    mapValue e (some x) = some (e x) := rfl

theorem mapValue_injective (e : Rat ≃o Rat) : Function.Injective (mapValue e) := by
  intro x y he
  cases x with
  | none => cases y <;> simp_all [mapValue]
  | some x =>
    cases y with
    | none => simp_all [mapValue]
    | some y => exact congrArg some (e.injective (Option.some.inj he))

theorem mapValue_lt_iff (e : Rat ≃o Rat) (x y : Value) :
    mapValue e x < mapValue e y ↔ x < y := by
  cases x <;> cases y
  · rfl
  · rfl
  · rfl
  · exact e.lt_iff_lt

theorem acceptingTrace_map {a q k : Nat} {A : Automaton a q k 0}
    {word : List (Letter Rat a)} {trace : List (Configuration Value q k)}
    (hr : AcceptingTrace A word trace) (e : Rat ≃o Rat) :
    AcceptingTrace A (word.map (mapLetter e)) (trace.map (mapConfiguration (mapValue e))) := by
  have hc : mapValue e ∘ noConstants = noConstants := funext fun i => Fin.elim0 i
  have hw : (inputWord word).map (mapLetter (mapValue e)) =
      inputWord (word.map (mapLetter e)) := by
    simp only [inputWord, List.map_map]
    rfl
  have hm := RegisterAutomata.acceptingTrace_map hr (mapValue e)
    (mapValue_injective e) (mapValue_lt_iff e)
  simpa only [AcceptingTrace, hc, mapValue_none, hw] using hm

theorem acceptingTrace_fixed {a q k : Nat} {A : Automaton a q k 0}
    (hu : Unambiguous A)
    {word : List (Letter Rat a)} {trace : List (Configuration Value q k)}
    (hr : AcceptingTrace A word trace) (e : Rat ≃o Rat)
    (hw : ∀ x ∈ word, e x.2 = x.2) :
    trace.map (mapConfiguration (mapValue e)) = trace := by
  have hm := acceptingTrace_map hr e
  have he : word.map (mapLetter e) = word := by
    apply (list_map_eq_self_iff _ _).mpr
    intro x hx
    exact Prod.ext rfl (hw x hx)
  rw [he] at hm
  exact hu word _ _ hm hr

theorem acceptingTrace_values_fixed {a q k : Nat} {A : Automaton a q k 0}
    (hu : Unambiguous A)
    {word : List (Letter Rat a)} {trace : List (Configuration Value q k)}
    (hr : AcceptingTrace A word trace) (e : Rat ≃o Rat)
    (hw : ∀ x ∈ word, e x.2 = x.2)
    (s : Configuration Value q k) (hs : s ∈ trace) (i : Fin k) :
    mapValue e (s.2 i) = s.2 i := by
  have ht := acceptingTrace_fixed hu hr e hw
  exact congrArg (fun t => t.2 i) ((list_map_eq_self_iff _ _).mp ht s hs)

/-- Whole-word support, with unrestricted future-data guessing retained. -/
theorem acceptingTrace_anchored {a q k : Nat} {A : Automaton a q k 0}
    (hu : Unambiguous A)
    {word : List (Letter Rat a)} {trace : List (Configuration Value q k)}
    (hr : AcceptingTrace A word trace)
    (s : Configuration Value q k) (hs : s ∈ trace) (i : Fin k) :
    s.2 i = none ∨ ∃ x ∈ word, s.2 i = some x.2 := by
  classical
  cases hv : s.2 i with
  | none => exact Or.inl rfl
  | some z =>
    right
    by_contra hn
    let atoms : Finset Rat := (word.map Prod.snd).toFinset
    have hz : z ∉ atoms := by
      intro hm
      obtain ⟨x, hx, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact hn ⟨x, hx, congrArg some he.symm⟩
    obtain ⟨eps, heps, hgap⟩ := finite_anchor_gap atoms z hz
    let e := bumpOrderIso z heps
    have hfix (x : Letter Rat a) (hx : x ∈ word) : e x.2 = x.2 := by
      apply bump_fixed_outside heps
      apply hgap
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
    have he := acceptingTrace_values_fixed hu hr e hfix s hs i
    rw [hv] at he
    exact bump_moves z heps (Option.some.inj he)

theorem accepts_nil_iff {a q k : Nat} (A : Automaton a q k 0) :
    Accepts A [] ↔ A.final A.initial = true :=
  RegisterAutomata.accepts_nil_iff A noConstants none

end RegisterAutomata.Dense
