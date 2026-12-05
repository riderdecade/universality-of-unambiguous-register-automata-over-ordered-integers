import RegisterAutomata.Computability.PostfixComputable
import RegisterAutomata.Dense.BoundedWordCheck

namespace RegisterAutomata.FiniteEnumerationComputable

variable {X : Type} [Primcodable X]

def extend (letters : List X) (words : List (List X)) : List (List X) :=
  letters.flatMap fun x => words.map (fun w => x :: w)

theorem extend_primrec : Primrec₂ (@extend X) := by
  have hmap : Primrec₂ (fun (p : List X × List (List X)) (x : X) =>
      p.2.map (fun w => x :: w)) := by
    apply Primrec.list_map (Primrec.snd.comp Primrec.fst)
    exact Primrec.list_cons.comp
      (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact Primrec.list_flatMap Primrec.fst hmap

/-- The existing representative-word enumerator is uniformly primitive recursive. -/
theorem wordsUpTo_primrec : Primrec₂ (@Dense.wordsUpTo X) := by
  have hstep : Primrec₂ (fun (letters : List X) (p : Nat × List (List X)) =>
      [] :: extend letters p.2) :=
    Primrec.list_cons.comp (Primrec.const [])
      (extend_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  have h := Primrec.nat_rec (Primrec.const ([[]] : List (List X))) hstep
  apply h.of_eq
  intro letters n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun ws => [] :: extend letters ws) ih

def tuples (letters : List X) : Nat → List (List X)
  | 0 => [[]]
  | k+1 => extend letters (tuples letters k)

theorem tuples_primrec : Primrec₂ (@tuples X) := by
  have hstep : Primrec₂ (fun (letters : List X) (p : Nat × List (List X)) =>
      extend letters p.2) :=
    extend_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  have h := Primrec.nat_rec (Primrec.const ([[]] : List (List X))) hstep
  apply h.of_eq
  intro letters n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (extend letters) ih

omit [Primcodable X] in
theorem mem_tuples (letters : List X) (k : Nat) (w : List X) :
    w ∈ tuples letters k ↔ w.length = k ∧ ∀ x ∈ w, x ∈ letters := by
  induction k generalizing w with
  | zero => cases w <;> simp [tuples]
  | succ k ih =>
    cases w with
    | nil => simp [tuples, extend]
    | cons x w =>
      simp only [tuples, extend, List.mem_flatMap, List.mem_map, List.cons.injEq]
      constructor
      · rintro ⟨y, hy, v, hv, rfl, rfl⟩
        obtain ⟨hlen, hm⟩ := (ih v).mp hv
        exact ⟨by simp [hlen], by simpa using And.intro hy hm⟩
      · rintro ⟨hlen, hm⟩
        refine ⟨x, hm x (by simp), w, (ih w).mpr ?_, rfl, rfl⟩
        exact ⟨by simpa using hlen, fun y hy => hm y (by simp [hy])⟩

def rankLetters (a L : Nat) : List (Nat × Nat) :=
  (List.range a).flatMap fun x => (List.range L).map fun j => (x,j+1)

theorem rankLetters_primrec : Primrec₂ rankLetters := by
  have hmap : Primrec₂ (fun (p : Nat × Nat) (x : Nat) =>
      (List.range p.2).map fun j => (x,j+1)) := by
    apply Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst))
    exact (Primrec.snd.comp Primrec.fst).pair
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))
  exact Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst) hmap

theorem mem_rankLetters (a L : Nat) (x : Nat × Nat) :
    x ∈ rankLetters a L ↔ x.1 < a ∧ 1 ≤ x.2 ∧ x.2 ≤ L := by
  simp only [rankLetters, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨s, hs, j, hj, he⟩
    cases he
    exact ⟨hs, by omega, by omega⟩
  · rintro ⟨hs, hlo, hhi⟩
    exact ⟨x.1, hs, x.2-1, by omega, Prod.ext rfl (by omega)⟩

def rankWords (a L : Nat) : List (List (Nat × Nat)) :=
  Dense.wordsUpTo (rankLetters a L) L

theorem rankWords_primrec : Primrec₂ rankWords :=
  wordsUpTo_primrec.comp rankLetters_primrec Primrec.snd

theorem rankWords_computable : Computable₂ rankWords := rankWords_primrec.to_comp

theorem mem_rankWords (a L : Nat) (w : List (Nat × Nat)) :
    w ∈ rankWords a L ↔ w.length ≤ L ∧
      ∀ x ∈ w, x.1 < a ∧ 1 ≤ x.2 ∧ x.2 ≤ L := by
  simp only [rankWords, Dense.mem_wordsUpTo, mem_rankLetters]

end RegisterAutomata.FiniteEnumerationComputable
