import RegisterAutomata.Dense.DenseModel
import RegisterAutomata.Dense.FiniteRunCheck

namespace RegisterAutomata.Dense

attribute [local instance] valueLT

instance valueDecidableLT : DecidableLT Value := fun x y =>
  match x, y with
  | some a, some b => inferInstanceAs (Decidable (a < b))
  | none, _ => isFalse (fun h => h)
  | some _, none => isFalse (fun h => h)

def wordValues {a : Nat} (word : List (Letter Rat a)) :
    Fin (word.length + 1) → Value :=
  Fin.cases none (fun i => some (word.get i).2)

theorem wordValues_cover {a : Nat} (word : List (Letter Rat a)) (v : Value)
    (hv : v = none ∨ ∃ x ∈ word, v = some x.2) :
    ∃ j, wordValues word j = v := by
  rcases hv with rfl | ⟨x, hx, rfl⟩
  · exact ⟨0, rfl⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_get.mp hx
    exact ⟨i.succ, congrArg (fun x : Letter Rat a => some x.2) hi⟩

/-- A terminating Boolean program for one rational word, without infinite search.
    Correctness for guessed registers uses unambiguity and whole-word anchoring. -/
def checkWord {a q k : Nat} (A : Automaton a q k 0) (word : List (Letter Rat a)) : Bool :=
  finiteRunCheck A noConstants (allConfigurations q k (word.length + 1) (wordValues word))
    (A.initial, fun _ => none) (inputWord word)

theorem checkWord_eq_true_iff {a q k : Nat} (A : Automaton a q k 0)
    (hu : Unambiguous A) (word : List (Letter Rat a)) :
    checkWord A word = true ↔ Accepts A word := by
  change finiteRunCheck A noConstants _ _ _ = true ↔ Accepts A word
  rw [finiteRunCheck_eq_true_iff]
  constructor
  · rintro ⟨trace, last, hr, hf, _⟩
    exact ⟨trace, last, hr, hf⟩
  · rintro ⟨trace, hr⟩
    obtain ⟨last, hrun, hf⟩ := hr
    refine ⟨trace, last, hrun, hf, ?_⟩
    intro s hs
    apply mem_allConfigurations
    intro i
    apply wordValues_cover
    exact acceptingTrace_anchored hu ⟨last, hrun, hf⟩ s hs i

end RegisterAutomata.Dense
