import RegisterAutomata.Dense.WordRepresentatives
import Mathlib.Data.List.FinRange

namespace RegisterAutomata.Dense

attribute [local instance] valueLT

/-- Executable enumeration, including the empty word, over a finite letter list. -/
def wordsUpTo {X : Type*} (letters : List X) : Nat → List (List X)
  | 0 => [[]]
  | n+1 => [] :: letters.flatMap (fun x => (wordsUpTo letters n).map (fun w => x :: w))

theorem mem_wordsUpTo {X : Type*} (letters : List X) (n : Nat) (w : List X) :
    w ∈ wordsUpTo letters n ↔ w.length ≤ n ∧ ∀ x ∈ w, x ∈ letters := by
  induction n generalizing w with
  | zero =>
    cases w <;> simp [wordsUpTo]
  | succ n ih =>
    cases w with
    | nil => simp [wordsUpTo]
    | cons x w =>
      simp only [wordsUpTo, List.mem_cons, List.cons_ne_nil, false_or, List.mem_flatMap,
        List.mem_map, List.cons.injEq]
      constructor
      · rintro ⟨y, hy, t, ht, hyx, htw⟩
        subst y
        subst t
        obtain ⟨hlen, hletters⟩ := (ih w).mp ht
        exact ⟨Nat.succ_le_succ hlen, by simpa using And.intro hy hletters⟩
      · rintro ⟨hlen, hletters⟩
        refine ⟨x, hletters x (by simp), w, (ih w).mpr ?_, rfl, rfl⟩
        exact ⟨Nat.le_of_succ_le_succ hlen, fun y hy => hletters y (by simp [hy])⟩

def finiteLetters (a L : Nat) : List (Fin a × Fin L) :=
  (List.finRange a).flatMap (fun x => (List.finRange L).map (fun j => (x,j)))

theorem mem_finiteLetters {a L : Nat} (x : Fin a × Fin L) :
    x ∈ finiteLetters a L := by
  simp [finiteLetters]

def allWords (a L : Nat) : List (List (Fin a × Fin L)) :=
  wordsUpTo (finiteLetters a L) L

theorem mem_allWords {a L : Nat} (w : List (Fin a × Fin L)) :
    w ∈ allWords a L ↔ w.length ≤ L := by
  rw [allWords, mem_wordsUpTo]
  exact and_iff_left (fun x _ => mem_finiteLetters x)

def expandWord {a L : Nat} (w : List (Fin a × Fin L)) : List (Letter Rat a) :=
  w.map (fun x => (x.1, ((x.2.val + 1 : Nat) : Rat)))

theorem length_expandWord {a L : Nat} (w : List (Fin a × Fin L)) :
    (expandWord w).length = w.length := List.length_map _

/-- Lift pointwise finite representative coverage to a finite indexed word. -/
theorem indexed_representative {a L : Nat} (word : List (Letter Rat a)) (e : Rat ≃o Rat)
    (he : ∀ x ∈ word, ∃ j : Fin L, e x.2 = (j.val + 1 : Nat)) :
    ∃ w : List (Fin a × Fin L),
      expandWord w = word.map (mapLetter e) ∧ w.length = word.length := by
  induction word with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x word ih =>
    obtain ⟨j, hj⟩ := he x (by simp)
    obtain ⟨w, hw, hlen⟩ := ih (fun y hy => he y (by simp [hy]))
    refine ⟨(x.1,j)::w, ?_, by simpa using congrArg Nat.succ hlen⟩
    change (x.1, ((j.val+1 : Nat) : Rat)) :: expandWord w = mapLetter e x :: word.map (mapLetter e)
    rw [hw]
    exact congrArg (fun z => z :: word.map (mapLetter e)) (Prod.ext rfl hj.symm)

/-- Boolean comparison over all finite representative words of length at most L. -/
def checkBounded {a q k q' k' : Nat}
    (A : Automaton a q k 0) (B : Automaton a q' k' 0) (L : Nat) : Bool :=
  (allWords a L).all (fun w => checkWord A (expandWord w) == checkWord B (expandWord w))

private theorem bool_equality (b c : Bool) : b = c ↔ (b = true ↔ c = true) := by
  cases b <;> cases c <;> decide

theorem checks_agree_iff {a q k q' k' : Nat}
    (A : Automaton a q k 0) (B : Automaton a q' k' 0)
    (hA : Unambiguous A) (hB : Unambiguous B) (word : List (Letter Rat a)) :
    (checkWord A word == checkWord B word) = true ↔ (Accepts A word ↔ Accepts B word) := by
  rw [beq_iff_eq, bool_equality, checkWord_eq_true_iff A hA, checkWord_eq_true_iff B hB]

/-- Exact bounded equivalence, not an unbounded equivalence decision theorem.
The two unambiguity premises justify finite accepting-run search. -/
theorem checkBounded_eq_true_iff {a q k q' k' : Nat}
    (A : Automaton a q k 0) (B : Automaton a q' k' 0)
    (hA : Unambiguous A) (hB : Unambiguous B) (L : Nat) :
    checkBounded A B L = true ↔
      ∀ word : List (Letter Rat a), word.length ≤ L →
        (Accepts A word ↔ Accepts B word) := by
  constructor
  · intro hc word hlen
    obtain ⟨e, he⟩ := word_representatives word hlen
    obtain ⟨w, hw, hwlen⟩ := indexed_representative word e he
    have hm : w ∈ allWords a L := (mem_allWords w).mpr (hwlen.trans_le hlen)
    have htest := List.all_eq_true.mp hc w hm
    have ha := (checks_agree_iff A B hA hB (expandWord w)).mp htest
    rw [hw] at ha
    exact (accepts_map_iff A word e).symm.trans (ha.trans (accepts_map_iff B word e))
  · intro hc
    apply List.all_eq_true.mpr
    intro w hw
    apply (checks_agree_iff A B hA hB (expandWord w)).mpr
    apply hc
    rw [length_expandWord]
    exact (mem_allWords w).mp hw

end RegisterAutomata.Dense
