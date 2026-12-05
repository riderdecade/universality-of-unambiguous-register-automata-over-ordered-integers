import Mathlib.Order.Hom.Basic

/-!
# Register automata over ordered data

Syntax and semantics. A data word is a finite word of pairs (letter, datum). An
automaton has `q` states, `k` registers, `c` named constants and an alphabet of
size `a`. A guard may compare the input datum, the old register values, the new
register values and the constants using `=` and `<`. New register values are
not computed: any values satisfying the guard are allowed (guessing).

A run records every state and register valuation. An automaton is *unambiguous*
if no word has two different accepting runs, and *universal* if every word has
an accepting run.
-/

namespace RegisterAutomata

inductive Term (k c : Nat) where
  | input
  | old (i : Fin k)
  | new (i : Fin k)
  | constant (i : Fin c)
  deriving DecidableEq

inductive Guard (k c : Nat) where
  | truth
  | equal (s t : Term k c)
  | less (s t : Term k c)
  | neg (g : Guard k c)
  | conj (g h : Guard k c)
  deriving DecidableEq

def Term.eval {α : Type} {k c : Nat} (constants : Fin c → α)
    (input : α) (old new : Fin k → α) : Term k c → α
  | .input => input
  | .old i => old i
  | .new i => new i
  | .constant i => constants i

def Guard.eval {α : Type} [LT α] {k c : Nat} (constants : Fin c → α)
    (input : α) (old new : Fin k → α) : Guard k c → Prop
  | .truth => True
  | .equal s t => s.eval constants input old new = t.eval constants input old new
  | .less s t => s.eval constants input old new < t.eval constants input old new
  | .neg g => ¬g.eval constants input old new
  | .conj g h => g.eval constants input old new ∧ h.eval constants input old new

structure Automaton (a q k c : Nat) where
  initial : Fin q
  final : Fin q → Bool
  guard : Fin q → Fin a → Fin q → Guard k c

abbrev Configuration (α : Type) (q k : Nat) := Fin q × (Fin k → α)
abbrev Letter (α : Type) (a : Nat) := Fin a × α

def Step {α : Type} [LT α] {a q k c : Nat} (A : Automaton a q k c)
    (constants : Fin c → α) (s : Configuration α q k) (x : Letter α a)
    (t : Configuration α q k) : Prop :=
  (A.guard s.1 x.1 t.1).eval constants x.2 s.2 t.2

/-- Trace records each complete state/valuation after an input is consumed.
The initial state is supplied separately; no syntactic transition identifier is counted. -/
inductive Run {α : Type} [LT α] {a q k c : Nat} (A : Automaton a q k c)
    (constants : Fin c → α) : Configuration α q k → List (Letter α a) →
      List (Configuration α q k) → Configuration α q k → Prop
  | nil (s) : Run A constants s [] [] s
  | cons {s t last x word trace} : Step A constants s x t →
      Run A constants t word trace last →
      Run A constants s (x :: word) (t :: trace) last

def AcceptingTrace {α : Type} [LT α] {a q k c : Nat} (A : Automaton a q k c)
    (constants : Fin c → α) (initialValue : α) (word : List (Letter α a))
    (trace : List (Configuration α q k)) : Prop :=
  ∃ last, Run A constants (A.initial, fun _ => initialValue) word trace last ∧
    A.final last.1 = true

def Accepts {α : Type} [LT α] {a q k c : Nat} (A : Automaton a q k c)
    (constants : Fin c → α) (initialValue : α) (word : List (Letter α a)) : Prop :=
  ∃ trace, AcceptingTrace A constants initialValue word trace

def Unambiguous {α : Type} [LT α] {a q k c : Nat} (A : Automaton a q k c)
    (constants : Fin c → α) (initialValue : α) : Prop :=
  ∀ word trace₁ trace₂, AcceptingTrace A constants initialValue word trace₁ →
    AcceptingTrace A constants initialValue word trace₂ → trace₁ = trace₂

def Universal {α : Type} [LT α] {a q k c : Nat} (A : Automaton a q k c)
    (constants : Fin c → α) (initialValue : α) : Prop :=
  ∀ word, Accepts A constants initialValue word

end RegisterAutomata
