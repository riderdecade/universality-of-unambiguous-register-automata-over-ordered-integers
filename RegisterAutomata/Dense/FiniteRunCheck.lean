import RegisterAutomata.Model.GuardCheck
import Mathlib.Data.List.FinRange

namespace RegisterAutomata

/-- An actual finite list of all index tuples, computed by structural recursion. -/
def allValuations : (k n : Nat) → List (Fin k → Fin n)
  | 0, _ => [Fin.elim0]
  | k + 1, n => (List.finRange n).flatMap fun x =>
      (allValuations k n).map fun tail => Fin.cases x tail

theorem mem_allValuations (k n : Nat) (v : Fin k → Fin n) :
    v ∈ allValuations k n := by
  induction k with
  | zero =>
    have he : v = Fin.elim0 := funext (fun i => Fin.elim0 i)
    simp [allValuations, he]
  | succ k ih =>
    apply List.mem_flatMap.mpr
    refine ⟨v 0, by simp, ?_⟩
    apply List.mem_map.mpr
    refine ⟨fun i => v i.succ, ih _, ?_⟩
    funext i
    cases i using Fin.cases <;> rfl

def allConfigurations {α : Type} (q k n : Nat) (values : Fin n → α) :
    List (Configuration α q k) :=
  (List.finRange q).flatMap fun control =>
    (allValuations k n).map fun tuple => (control, values ∘ tuple)

theorem mem_allConfigurations {α : Type} {q k n : Nat} (values : Fin n → α)
    (s : Configuration α q k) (hs : ∀ i, ∃ j, values j = s.2 i) :
    s ∈ allConfigurations q k n values := by
  classical
  choose tuple htuple using hs
  apply List.mem_flatMap.mpr
  refine ⟨s.1, by simp, List.mem_map.mpr ?_⟩
  refine ⟨tuple, mem_allValuations k n tuple, ?_⟩
  exact Prod.ext rfl (funext htuple)

theorem values_of_mem_allConfigurations {α : Type} {q k n : Nat}
    (values : Fin n → α) (s : Configuration α q k)
    (hs : s ∈ allConfigurations q k n values) (i : Fin k) :
    ∃ j, values j = s.2 i := by
  obtain ⟨control, _, he⟩ := List.mem_flatMap.mp hs
  have hm := List.mem_map.mp he
  obtain ⟨tuple, _, rfl⟩ := hm
  exact ⟨tuple i, rfl⟩

/-- Total finite search. The caller supplies the finite allowed configurations;
    completeness for an infinite data domain requires a separate anchoring proof. -/
def finiteRunCheck {α : Type} [LT α] [DecidableEq α] [DecidableLT α]
    {a q k c : Nat} (A : Automaton a q k c) (constants : Fin c → α)
    (allowed : List (Configuration α q k)) :
    Configuration α q k → List (Letter α a) → Bool
  | s, [] => A.final s.1
  | s, x :: word => allowed.any fun t =>
      (A.guard s.1 x.1 t.1).check constants x.2 s.2 t.2 &&
        finiteRunCheck A constants allowed t word

theorem finiteRunCheck_eq_true_iff {α : Type} [LT α] [DecidableEq α] [DecidableLT α]
    {a q k c : Nat} (A : Automaton a q k c) (constants : Fin c → α)
    (allowed : List (Configuration α q k)) (s : Configuration α q k)
    (word : List (Letter α a)) :
    finiteRunCheck A constants allowed s word = true ↔
      ∃ trace last, Run A constants s word trace last ∧
        A.final last.1 = true ∧ ∀ t ∈ trace, t ∈ allowed := by
  induction word generalizing s with
  | nil =>
    constructor
    · intro h
      exact ⟨[], s, .nil _, h, by simp⟩
    · rintro ⟨trace, last, hr, hf, _⟩
      cases hr
      exact hf
  | cons x word ih =>
    simp only [finiteRunCheck, List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨t, ht, hg, hr⟩
      obtain ⟨trace, last, hrun, hf, ha⟩ := (ih t).mp hr
      refine ⟨t :: trace, last, .cons ((Guard.check_eq_true_iff ..).mp hg) hrun, hf, ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ht
      · exact ha u hu
    · rintro ⟨trace, last, hrun, hf, ha⟩
      cases hrun with
      | @cons _ t _ _ _ trace hstep hr =>
        refine ⟨t, ha t (by simp), (Guard.check_eq_true_iff ..).mpr hstep, ?_⟩
        exact (ih t).mpr ⟨trace, last, hr, hf, fun u hu => ha u (by simp [hu])⟩

end RegisterAutomata
