import RegisterAutomata.Wire.WireWordCorrect
import RegisterAutomata.Computability.PrimitiveLoops

namespace RegisterAutomata.WireAutomaton

def scan (A B : Machine) (words : List (List Letter)) : Bool :=
  PrimitiveLoops.every (PrimitiveLoops.compare checkWord) ((A,B),words)

theorem scan_primrec : Primrec (fun p : (Machine × Machine) × List (List Letter) =>
    scan p.1.1 p.1.2 p.2) :=
  PrimitiveLoops.every_primrec (PrimitiveLoops.compare checkWord)
    (PrimitiveLoops.compare_primrec checkWord checkWord_primrec)

abbrev BoundedArgs := (Machine × Machine) × Nat × Nat

def checkBounded (p : BoundedArgs) : Bool :=
  scan p.1.1 p.1.2 (FiniteEnumerationComputable.rankWords p.2.1 p.2.2)

theorem checkBounded_primrec : Primrec checkBounded := by
  have hw : Primrec (fun p : BoundedArgs =>
      FiniteEnumerationComputable.rankWords p.2.1 p.2.2) :=
    FiniteEnumerationComputable.rankWords_primrec.comp
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hi : Primrec (fun p : BoundedArgs => (p.1,
      FiniteEnumerationComputable.rankWords p.2.1 p.2.2)) := Primrec.fst.pair hw
  exact (scan_primrec.comp hi).of_eq (fun _ => rfl)

theorem checkBounded_computable : Computable checkBounded := checkBounded_primrec.to_comp

def representative {a L : Nat} (w : List (Fin a × Fin L)) : List Letter :=
  w.map fun x => (x.1.val,x.2.val+1)

theorem wordsUpTo_map {X Y : Type} (f : X → Y) (letters : List X) (L : Nat) :
    Dense.wordsUpTo (letters.map f) L = (Dense.wordsUpTo letters L).map (List.map f) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [Dense.wordsUpTo, ih, List.map_cons, List.map_nil,
      List.flatMap_map, List.map_flatMap, List.map_map]
    rfl

theorem rankLetters_eq (a L : Nat) :
    FiniteEnumerationComputable.rankLetters a L =
      (Dense.finiteLetters a L).map (fun x => (x.1.val,x.2.val+1)) := by
  have hr (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  simp only [FiniteEnumerationComputable.rankLetters, Dense.finiteLetters,
    List.map_flatMap, List.map_map]
  rw [← hr a, ← hr L]
  simp only [List.flatMap_map, List.map_map]
  rfl

theorem rankWords_eq (a L : Nat) :
    FiniteEnumerationComputable.rankWords a L = (Dense.allWords a L).map representative := by
  rw [FiniteEnumerationComputable.rankWords, rankLetters_eq, wordsUpTo_map]
  rfl

theorem checkWord_representative {a q k L : Nat} (A : Automaton a q k 0)
    (hu : Dense.Unambiguous A) (w : List (Fin a × Fin L)) :
    checkWord (encodeMachine A,representative w) = Dense.checkWord A (Dense.expandWord w) := by
  let v : List (RegisterAutomata.Letter Nat a) := w.map fun x => (x.1,x.2.val+1)
  have hp : ∀ x ∈ v, x.2 ≠ 0 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact Nat.succ_ne_zero _
  have h := checkWord_eq_dense A hu v hp
  simpa only [v, representative, rationalWord, Dense.expandWord, List.map_map,
    Function.comp_def, letter] using h

theorem scan_representatives {a q k q' k' L : Nat}
    (A : Automaton a q k 0) (B : Automaton a q' k' 0)
    (hA : Dense.Unambiguous A) (hB : Dense.Unambiguous B)
    (words : List (List (Fin a × Fin L))) :
    scan (encodeMachine A) (encodeMachine B) (words.map representative) =
      words.all (fun w => Dense.checkWord A (Dense.expandWord w) ==
        Dense.checkWord B (Dense.expandWord w)) := by
  induction words with
  | nil => rfl
  | cons w words ih =>
    change ((checkWord (encodeMachine A,representative w) ==
      checkWord (encodeMachine B,representative w)) &&
      scan (encodeMachine A) (encodeMachine B) (words.map representative)) = _
    rw [checkWord_representative A hA, checkWord_representative B hB, ih]
    rfl

theorem checkBounded_eq_dense {a q k q' k' : Nat}
    (A : Automaton a q k 0) (B : Automaton a q' k' 0)
    (hA : Dense.Unambiguous A) (hB : Dense.Unambiguous B) (L : Nat) :
    checkBounded ((encodeMachine A,encodeMachine B),a,L) = Dense.checkBounded A B L := by
  rw [checkBounded, rankWords_eq, scan_representatives A B hA hB]
  rfl

end RegisterAutomata.WireAutomaton
