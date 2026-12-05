import RegisterAutomata.Wire.WireTypedRun

namespace RegisterAutomata.WireAutomaton

def denseSearch {a q k c : Nat} (A : Automaton a q k c)
    (constants : Fin c → Dense.Value) (allowed : List (Configuration Dense.Value q k))
    (initial : Configuration Dense.Value q k)
    (word : List (RegisterAutomata.Letter Dense.Value a)) : Bool :=
  @finiteRunCheck Dense.Value Dense.valueLT inferInstance Dense.valueDecidableLT
    a q k c A constants allowed initial word

/-- The rank runtime implements the actual dense bottom semantics at every step. -/
theorem rankSearch_dense {a q k c : Nat} (A : Automaton a q k c)
    (constants : Fin c → Nat) (allowed : List (Configuration Nat q k))
    (s : Configuration Nat q k) (word : List (RegisterAutomata.Letter Nat a)) :
    rankSearch A constants allowed s word =
      denseSearch A (PostfixGuard.rankValue ∘ constants)
        (allowed.map (mapConfiguration PostfixGuard.rankValue))
        (mapConfiguration PostfixGuard.rankValue s)
        (word.map (mapLetter PostfixGuard.rankValue)) := by
  induction word generalizing s with
  | nil => rfl
  | cons x word ih =>
    change allowed.any (fun t => PostfixGuard.check constants x.2 s.2 t.2 (A.guard s.1 x.1 t.1) &&
      rankSearch A constants allowed t word) = _
    simp only [List.map_cons, denseSearch, finiteRunCheck, List.any_map]
    congr 1
    funext t
    rw [PostfixGuard.check_rankValue, ih]
    rfl

theorem runCheck_dense {a q k c : Nat} (A : Automaton a q k c)
    (constants : Fin c → Nat) (allowed : List (Configuration Nat q k))
    (s : Configuration Nat q k) (hs : s ∈ allowed) (word : List (RegisterAutomata.Letter Nat a)) :
    runCheck ((encodeTable A,List.ofFn constants),List.ofFn A.final,cfg s,
      allowed.map cfg,word.map letter) =
      denseSearch A (PostfixGuard.rankValue ∘ constants)
        (allowed.map (mapConfiguration PostfixGuard.rankValue))
        (mapConfiguration PostfixGuard.rankValue s)
        (word.map (mapLetter PostfixGuard.rankValue)) := by
  rw [runCheck_encoded A constants allowed s hs word, rankSearch_dense]

theorem allConfigurations_map {α β : Type} (f : α → β) (q k n : Nat)
    (values : Fin n → α) :
    (allConfigurations q k n values).map (mapConfiguration f) =
      allConfigurations q k n (f ∘ values) := by
  simp only [allConfigurations, List.map_flatMap, List.map_map, Function.comp_def]
  rfl

end RegisterAutomata.WireAutomaton
