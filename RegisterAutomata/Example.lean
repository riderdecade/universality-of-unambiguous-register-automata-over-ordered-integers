import RegisterAutomata.Statement.Input

/-!
# A worked example

One letter, one register, three states. The automaton guesses the datum that the
word will end with, remembers it, and checks the guess on the last letter.

* state 0: initial and accepting (the empty word);
* state 1: carries the guess;
* state 2: accepting, with no outgoing transition.

It accepts every word, and each word has exactly one accepting run although
infinitely many guesses are possible: only the right one survives. So it is an
unambiguous universal automaton, and guessing is essential to how it works.
-/

namespace RegisterAutomata.Example

/-- The register keeps its value. -/
def keep : Guard 1 1 := .equal (.new 0) (.old 0)

/-- The transition guards. The alphabet has a single letter. -/
def guard : Fin 3 → Fin 1 → Fin 3 → Guard 1 1 := fun s _ t =>
  if s = 0 ∧ t = 2 then .equal (.new 0) .input
  else if s = 0 ∧ t = 1 then .truth
  else if s = 1 ∧ t = 1 then keep
  else if s = 1 ∧ t = 2 then .conj (.equal .input (.old 0)) keep
  else .neg .truth

/-- State 0 is initial; states 0 and 2 accept. -/
def automaton : Automaton 1 3 1 1 := ⟨0, fun q => decide (q ≠ 1), guard⟩

/-- The only named constant is 0. -/
def constants : Fin 1 → Int := fun _ => 0

def lastDatum : IntegerInput where
  alphabetSize := 1
  controlSize := 3
  registerCount := 1
  namedConstantCount := 1
  alphabet_nonempty := Nat.one_pos
  constants := constants
  zeroName := 0
  zeroName_value := rfl
  automaton := automaton

private abbrev A := automaton
private abbrev c := constants

private theorem reg_eq {u v : Fin 1 → Int} (h : u 0 = v 0) : u = v := by
  funext i
  rw [Subsingleton.elim i 0]
  exact h

/-! What a single step can do from each state. -/

private theorem step0 {u v : Fin 1 → Int} {x : Letter Int 1} {t : Fin 3}
    (h : Step A c (0, u) x (t, v)) : t = 1 ∨ (t = 2 ∧ v 0 = x.2) := by
  match t, h with
  | 0, h => exact absurd trivial h
  | 1, _ => exact .inl rfl
  | 2, h => exact .inr ⟨rfl, h⟩

private theorem step1 {u v : Fin 1 → Int} {x : Letter Int 1} {t : Fin 3}
    (h : Step A c (1, u) x (t, v)) : v = u ∧ (t = 1 ∨ (t = 2 ∧ x.2 = u 0)) := by
  match t, h with
  | 0, h => exact absurd trivial h
  | 1, h => exact ⟨reg_eq h, .inl rfl⟩
  | 2, h => exact ⟨reg_eq h.2, .inr ⟨rfl, h.1⟩⟩

private theorem step2 {u v : Fin 1 → Int} {x : Letter Int 1} {t : Fin 3}
    (h : Step A c (2, u) x (t, v)) : False := by
  match t, h with
  | 0, h => exact h trivial
  | 1, h => exact h trivial
  | 2, h => exact h trivial

private theorem from2 {u : Fin 1 → Int} {w : List (Letter Int 1)} {tr last}
    (h : Run A c (2, u) w tr last) : w = [] ∧ tr = [] ∧ last = (2, u) := by
  cases h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons hs _ => exact (step2 hs).elim

/-- From state 1 an accepting run exists only if the last datum equals the
register, and then it is determined. -/
private theorem from1 (u : Fin 1 → Int) (w : List (Letter Int 1)) :
    ∀ (hw : w ≠ []) tr last, Run A c (1, u) w tr last → A.final last.1 = true →
      (w.getLast hw).2 = u 0 ∧ tr = List.replicate (w.length - 1) (1, u) ++ [(2, u)] := by
  induction w with
  | nil => intro hw; exact absurd rfl hw
  | cons x w ih =>
    intro _ tr last h hf
    cases h with
    | @cons _ t _ _ _ rest hs hr =>
      obtain ⟨t, v⟩ := t
      obtain ⟨rfl, rfl | ⟨rfl, hx⟩⟩ := step1 hs
      · cases w with
        | nil =>
          cases hr
          exact absurd hf (by show ¬decide ((1 : Fin 3) ≠ 1) = true; decide)
        | cons y w =>
          obtain ⟨hlast, htr⟩ := ih (List.cons_ne_nil y w) _ _ hr hf
          refine ⟨by simpa [List.getLast_cons] using hlast, ?_⟩
          simp [htr, List.replicate_succ]
      · obtain ⟨rfl, rfl, _⟩ := from2 hr
        exact ⟨hx, rfl⟩

private theorem run1 (u : Fin 1 → Int) (w : List (Letter Int 1)) :
    ∀ hw : w ≠ [], (w.getLast hw).2 = u 0 →
      ∃ tr, Run A c (1, u) w tr (2, u) := by
  induction w with
  | nil => intro hw; exact absurd rfl hw
  | cons x w ih =>
    intro _ hx
    cases w with
    | nil =>
      have hs : Step A c (1, u) x (2, u) := ⟨hx, rfl⟩
      exact ⟨_, .cons hs (.nil _)⟩
    | cons y w =>
      obtain ⟨tr, h⟩ := ih (List.cons_ne_nil y w) (by simpa [List.getLast_cons] using hx)
      have hs : Step A c (1, u) x (1, u) := rfl
      exact ⟨_, .cons hs h⟩

theorem lastDatum_universal : lastDatum.Universal := by
  intro w
  match w with
  | [] => exact ⟨[], _, .nil _, by decide⟩
  | [x] =>
    have hs : Step A c (0, fun _ => 0) x (2, fun _ => x.2) := rfl
    exact ⟨_, _, .cons hs (.nil _), by show decide ((2 : Fin 3) ≠ 1) = true; decide⟩
  | x :: y :: w =>
    let g : Int := ((y :: w).getLast (List.cons_ne_nil y w)).2
    obtain ⟨tr, h⟩ := run1 (fun _ => g) (y :: w) (List.cons_ne_nil y w) rfl
    have hs : Step A c (0, fun _ => 0) x (1, fun _ => g) := trivial
    exact ⟨_, _, .cons hs h, by show decide ((2 : Fin 3) ≠ 1) = true; decide⟩

/-- The trace of the accepting run of a word. -/
def expected : List (Letter Int 1) → List (Configuration Int 3 1)
  | [] => []
  | [x] => [(2, fun _ => x.2)]
  | _ :: y :: w =>
    let g : Int := ((y :: w).getLast (List.cons_ne_nil y w)).2
    (1, fun _ => g) :: (List.replicate w.length (1, fun _ => g) ++ [(2, fun _ => g)])

/-- Every accepting run of a word has the expected trace. -/
private theorem trace_eq (w : List (Letter Int 1)) (tr : List (Configuration Int 3 1))
    (h : AcceptingTrace A c 0 w tr) : tr = expected w := by
  obtain ⟨last, h, hf⟩ := h
  match w with
  | [] =>
    cases h
    rfl
  | [x] =>
    cases h with
    | @cons _ s _ _ _ _ hs hr =>
      obtain ⟨s, v⟩ := s
      cases hr
      rcases step0 hs with rfl | ⟨rfl, hv⟩
      · exact absurd hf (by show ¬decide ((1 : Fin 3) ≠ 1) = true; decide)
      · rw [reg_eq (v := fun _ => x.2) hv]
        rfl
  | x :: y :: w =>
    cases h with
    | @cons _ s _ _ _ _ hs hr =>
      obtain ⟨s, v⟩ := s
      rcases step0 hs with rfl | ⟨rfl, _⟩
      · obtain ⟨hlast, htr⟩ := from1 v (y :: w) (List.cons_ne_nil y w) _ _ hr hf
        have hv : v = fun _ => ((y :: w).getLast (List.cons_ne_nil y w)).2 := reg_eq hlast.symm
        subst hv
        simpa [expected] using htr
      · exact absurd (from2 hr).1 (List.cons_ne_nil y w)

theorem lastDatum_unambiguous : lastDatum.Unambiguous := by
  intro w tr₁ tr₂ h₁ h₂
  exact (trace_eq w tr₁ h₁).trans (trace_eq w tr₂ h₂).symm

end RegisterAutomata.Example
