import RegisterAutomata.Compact.CompactProtocol

namespace RegisterAutomata.Compact
attribute [local instance] Dense.valueLT

def trivialAutomaton (a c : Nat) : Automaton a 1 0 c where
  initial := 0
  final := fun _ => true
  guard := fun _ _ _ => .truth

theorem trivial_universal {D : Type} [LT D] {a c : Nat}
    (cs : Fin c → D) (init : D) : Universal (trivialAutomaton a c) cs init := by
  intro w
  let v : Configuration D 1 0 := (0,fun _ => init)
  have hr : Run (trivialAutomaton a c) cs v w (w.map (fun _ => v)) v := by
    induction w with
    | nil => exact .nil _
    | cons x w ih => exact .cons trivial ih
  exact ⟨_,v,hr,rfl⟩

theorem trivial_unambiguous {D : Type} [LT D] {a c : Nat}
    (cs : Fin c → D) (init : D) : Unambiguous (trivialAutomaton a c) cs init := by
  intro w tr₁ tr₂ h₁ h₂
  obtain ⟨_,hr₁,_⟩ := h₁
  obtain ⟨_,hr₂,_⟩ := h₂
  apply List.ext_getElem
  · exact (run_length hr₁).trans (run_length hr₂).symm
  · intro i h₁ h₂
    exact Subsingleton.elim _ _

/-- Reuses the same real protocol with zero work registers, hence exactly
one anchor register. Its source is the total one-state machine. -/
noncomputable def validChecker {a c s : Nat} (spec : Prefix.CoreSpec s c) :=
  compactCompile spec (trivialAutomaton a c)

theorem checker_unambiguous {a c s : Nat} (spec : Prefix.CoreSpec s c) (l : Int) :
    Dense.Unambiguous (validChecker (a := a) spec) :=
  compiled_unambiguous spec _ l (trivial_unambiguous _ _)

theorem checker_accepts_iff {a c s : Nat} (spec : Prefix.CoreSpec s c) (l : Int)
    (w : List (Letter Rat (inputCount a s+1))) :
    Dense.Accepts (validChecker spec) w ↔
      ∃ anchor : Rat, ∃ w' : List (Letter (Data l s) a), w = fullWord spec l anchor w' := by
  constructor
  · rintro ⟨tr,ht⟩
    obtain ⟨anchor,w',_,hw,_,_⟩ := accepting_word_decode spec _ l w tr ht
    exact ⟨anchor,w',hw⟩
  · rintro ⟨anchor,w',rfl⟩
    exact (accepts_fullWord_iff spec _ l anchor w').mpr (trivial_universal _ _ w')

theorem compiled_language_subset_checker {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (l : Int) (w : List (Letter Rat (inputCount a s+1)))
    (h : Dense.Accepts (compactCompile spec A) w) : Dense.Accepts (validChecker spec) w := by
  obtain ⟨tr,ht⟩ := h
  obtain ⟨anchor,w',_,hw,_,_⟩ := accepting_word_decode spec A l w tr ht
  exact (checker_accepts_iff spec l w).mpr ⟨anchor,w',hw⟩

/-- All rational words are quantified, including malformed prefixes and
invalid tag/payload combinations. No unambiguity premise is needed here. -/
theorem equivalent_checker_iff_universal {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (l : Int) :
    Dense.Equivalent (compactCompile spec A) (validChecker spec) ↔
      Universal A (sourceConstants spec l) (sourceInitial spec l) := by
  constructor
  · intro he w
    apply (accepts_fullWord_iff spec A l 0 w).mp
    exact (he (fullWord spec l 0 w)).mpr
      ((checker_accepts_iff spec l _).mpr ⟨0,w,rfl⟩)
  · intro hu w
    constructor
    · exact compiled_language_subset_checker spec A l w
    · intro hc
      obtain ⟨anchor,w',hw⟩ := (checker_accepts_iff spec l w).mp hc
      rw [hw]
      exact (accepts_fullWord_iff spec A l anchor w').mpr (hu w')

theorem compact_pair_correct {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (l : Int)
    (hu : Unambiguous A (sourceConstants spec l) (sourceInitial spec l)) :
    Dense.Unambiguous (compactCompile spec A) ∧ Dense.Unambiguous (validChecker (a := a) spec) ∧
      (Dense.Equivalent (compactCompile spec A) (validChecker spec) ↔
        Universal A (sourceConstants spec l) (sourceInitial spec l)) :=
  ⟨compiled_unambiguous spec A l hu,checker_unambiguous spec l,
    equivalent_checker_iff_universal spec A l⟩

end RegisterAutomata.Compact
