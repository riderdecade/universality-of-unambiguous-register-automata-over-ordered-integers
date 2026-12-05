import RegisterAutomata.Wire.WireWord

namespace RegisterAutomata.WireAutomaton

attribute [local instance] Dense.valueLT

def rationalWord {a : Nat} (word : List (RegisterAutomata.Letter Nat a)) :
    List (RegisterAutomata.Letter Rat a) := word.map fun x => (x.1,(x.2 : Rat))

theorem rank_inputWord {a : Nat} (word : List (RegisterAutomata.Letter Nat a))
    (hpos : ∀ x ∈ word, x.2 ≠ 0) :
    word.map (mapLetter PostfixGuard.rankValue) = Dense.inputWord (rationalWord word) := by
  simp only [Dense.inputWord, rationalWord, List.map_map]
  apply List.map_congr_left
  intro x hx
  exact Prod.ext rfl (by simp [mapLetter, PostfixGuard.rankValue, hpos x hx])

/-- Whole-word anchoring supplies all guessed values needed by the finite runtime.
    Positivity is precisely the domain of rank representatives, not a register restriction. -/
theorem rankCheckWord_correct {a q k : Nat} (A : Automaton a q k 0)
    (hu : Dense.Unambiguous A) (word : List (RegisterAutomata.Letter Nat a))
    (hpos : ∀ x ∈ word, x.2 ≠ 0) :
    rankCheckWord A word = true ↔ Dense.Accepts A (rationalWord word) := by
  have hc : PostfixGuard.rankValue ∘ (Fin.elim0 : Fin 0 → Nat) = Dense.noConstants :=
    funext fun i => Fin.elim0 i
  rw [rankCheckWord, rankSearch_dense, allConfigurations_map, hc, rank_inputWord word hpos]
  change denseSearch A Dense.noConstants
    (allConfigurations q k (word.length+1) (PostfixGuard.rankValue ∘ nativeWordValues word))
    (A.initial, fun _ => none) (Dense.inputWord (rationalWord word)) = true ↔ _
  rw [denseSearch, finiteRunCheck_eq_true_iff]
  constructor
  · rintro ⟨trace,last,hr,hf,_⟩
    exact ⟨trace,last,hr,hf⟩
  · rintro ⟨trace,hr⟩
    obtain ⟨last,hrun,hfinal⟩ := hr
    refine ⟨trace,last,hrun,hfinal,?_⟩
    intro s hs
    apply mem_allConfigurations
    intro i
    have ha := Dense.acceptingTrace_anchored hu ⟨last,hrun,hfinal⟩ s hs i
    rcases ha with hn | ⟨x,hx,he⟩
    · exact ⟨0,hn.symm⟩
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp hy
      refine ⟨j.succ,?_⟩
      change PostfixGuard.rankValue (word.get j).2 = s.2 i
      rw [hj]
      simpa [PostfixGuard.rankValue, hpos y hy] using he.symm

theorem checkWord_correct {a q k : Nat} (A : Automaton a q k 0)
    (hu : Dense.Unambiguous A) (word : List (RegisterAutomata.Letter Nat a))
    (hpos : ∀ x ∈ word, x.2 ≠ 0) :
    checkWord (encodeMachine A,word.map letter) = true ↔
      Dense.Accepts A (rationalWord word) := by
  rw [checkWord_encoded, rankCheckWord_correct A hu word hpos]

theorem checkWord_eq_dense {a q k : Nat} (A : Automaton a q k 0)
    (hu : Dense.Unambiguous A) (word : List (RegisterAutomata.Letter Nat a))
    (hpos : ∀ x ∈ word, x.2 ≠ 0) :
    checkWord (encodeMachine A,word.map letter) = Dense.checkWord A (rationalWord word) := by
  apply Bool.eq_iff_iff.mpr
  exact (checkWord_correct A hu word hpos).trans
    (Dense.checkWord_eq_true_iff A hu (rationalWord word)).symm

end RegisterAutomata.WireAutomaton
