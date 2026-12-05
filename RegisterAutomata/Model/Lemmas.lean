import RegisterAutomata.Statement.Automaton
import Mathlib.Order.Hom.Basic

/-! Lemmas on the relational syntax and trace semantics.
No data restriction, determinism, or non-guessing hypothesis is imposed.
-/

namespace RegisterAutomata

def mapConfiguration {α β : Type} {q k : Nat} (f : α → β)
    (s : Configuration α q k) : Configuration β q k := (s.1, f ∘ s.2)

def mapLetter {α β : Type} {a : Nat} (f : α → β)
    (x : Letter α a) : Letter β a := (x.1, f x.2)

@[simp] theorem Term.eval_map {α β : Type} {k c : Nat} (f : α → β)
    (constants : Fin c → α) (input : α) (old new : Fin k → α) (t : Term k c) :
    t.eval (f ∘ constants) (f input) (f ∘ old) (f ∘ new) =
      f (t.eval constants input old new) := by
  cases t <;> rfl

theorem Guard.eval_map_iff {α β : Type} [LT α] [LT β] {k c : Nat}
    (f : α → β) (hinj : Function.Injective f)
    (hlt : ∀ x y, f x < f y ↔ x < y)
    (constants : Fin c → α) (input : α) (old new : Fin k → α) (g : Guard k c) :
    g.eval (f ∘ constants) (f input) (f ∘ old) (f ∘ new) ↔
      g.eval constants input old new := by
  induction g with
  | truth => rfl
  | equal s t => simp only [Guard.eval, Term.eval_map, hinj.eq_iff]
  | less s t => simp only [Guard.eval, Term.eval_map, hlt]
  | neg g ih => exact not_congr ih
  | conj g h ihg ihh => exact and_congr ihg ihh

theorem step_map_iff {α β : Type} [LT α] [LT β] {a q k c : Nat}
    (A : Automaton a q k c) (f : α → β) (hinj : Function.Injective f)
    (hlt : ∀ x y, f x < f y ↔ x < y) (constants : Fin c → α)
    (s t : Configuration α q k) (x : Letter α a) :
    Step A (f ∘ constants) (mapConfiguration f s) (mapLetter f x) (mapConfiguration f t) ↔
      Step A constants s x t :=
  Guard.eval_map_iff f hinj hlt constants x.2 s.2 t.2 (A.guard s.1 x.1 t.1)

theorem Run.map {α β : Type} [LT α] [LT β] {a q k c : Nat}
    {A : Automaton a q k c} {constants : Fin c → α}
    {s last : Configuration α q k} {word : List (Letter α a)}
    {trace : List (Configuration α q k)} (h : Run A constants s word trace last)
    (f : α → β) (hinj : Function.Injective f) (hlt : ∀ x y, f x < f y ↔ x < y) :
    Run A (f ∘ constants) (mapConfiguration f s) (word.map (mapLetter f))
      (trace.map (mapConfiguration f)) (mapConfiguration f last) := by
  induction h with
  | nil s => exact .nil _
  | cons hs hr ih => exact .cons ((step_map_iff A f hinj hlt constants _ _ _).mpr hs) ih

theorem acceptingTrace_map {α β : Type} [LT α] [LT β] {a q k c : Nat}
    {A : Automaton a q k c} {constants : Fin c → α} {initialValue : α}
    {word : List (Letter α a)} {trace : List (Configuration α q k)}
    (h : AcceptingTrace A constants initialValue word trace)
    (f : α → β) (hinj : Function.Injective f) (hlt : ∀ x y, f x < f y ↔ x < y) :
    AcceptingTrace A (f ∘ constants) (f initialValue) (word.map (mapLetter f))
      (trace.map (mapConfiguration f)) := by
  obtain ⟨last, hrun, hfinal⟩ := h
  exact ⟨mapConfiguration f last, hrun.map f hinj hlt, hfinal⟩

theorem run_length {α : Type} [LT α] {a q k c : Nat}
    {A : Automaton a q k c} {constants : Fin c → α}
    {s last : Configuration α q k} {word : List (Letter α a)}
    {trace : List (Configuration α q k)} (h : Run A constants s word trace last) :
    trace.length = word.length := by
  induction h with
  | nil => rfl
  | cons hs hr ih => exact congrArg Nat.succ ih

theorem accepts_nil_iff {α : Type} [LT α] {a q k c : Nat}
    (A : Automaton a q k c) (constants : Fin c → α) (initialValue : α) :
    Accepts A constants initialValue [] ↔ A.final A.initial = true := by
  constructor
  · rintro ⟨trace, last, hrun, hfinal⟩
    cases hrun
    exact hfinal
  · intro h
    exact ⟨[], (A.initial, fun _ => initialValue), .nil _, h⟩

end RegisterAutomata
