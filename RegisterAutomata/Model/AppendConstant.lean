import RegisterAutomata.Model.Lemmas
import Mathlib.Data.Fin.Tuple.Basic

namespace RegisterAutomata.AppendConstant

def term {k c : Nat} : Term k c → Term k (c+1)
  | .input => .input
  | .old i => .old i
  | .new i => .new i
  | .constant i => .constant i.castSucc

def guard {k c : Nat} : Guard k c → Guard k (c+1)
  | .truth => .truth
  | .equal s t => .equal (term s) (term t)
  | .less s t => .less (term s) (term t)
  | .neg g => .neg (guard g)
  | .conj g h => .conj (guard g) (guard h)

def automaton {a q k c : Nat} (A : Automaton a q k c) : Automaton a q k (c+1) where
  initial := A.initial
  final := A.final
  guard p x t := guard (A.guard p x t)

theorem term_eval {D : Type} {k c : Nat} (cs : Fin c → D) (extra input : D)
    (old new : Fin k → D) (t : Term k c) :
    (term t).eval (Fin.snoc cs extra) input old new = t.eval cs input old new := by
  cases t <;> simp [term,Term.eval]

theorem guard_eval {D : Type} [LT D] {k c : Nat} (cs : Fin c → D) (extra input : D)
    (old new : Fin k → D) (g : Guard k c) :
    (guard g).eval (Fin.snoc cs extra) input old new ↔ g.eval cs input old new := by
  induction g <;> simp_all [guard,Guard.eval,term_eval]

theorem step_iff {D : Type} [LT D] {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → D) (extra : D) (s t : Configuration D q k) (x : Letter D a) :
    Step (automaton A) (Fin.snoc cs extra) s x t ↔ Step A cs s x t :=
  guard_eval cs extra x.2 s.2 t.2 (A.guard s.1 x.1 t.1)

theorem run_forward {D : Type} [LT D] {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → D) (extra : D) {s t : Configuration D q k}
    {w : List (Letter D a)} {tr : List (Configuration D q k)} (h : Run A cs s w tr t) :
    Run (automaton A) (Fin.snoc cs extra) s w tr t := by
  induction h with
  | nil => exact .nil _
  | cons hs hr ih => exact .cons ((step_iff A cs extra _ _ _).mpr hs) ih

theorem run_backward {D : Type} [LT D] {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → D) (extra : D) {s t : Configuration D q k}
    {w : List (Letter D a)} {tr : List (Configuration D q k)}
    (h : Run (automaton A) (Fin.snoc cs extra) s w tr t) : Run A cs s w tr t := by
  induction h with
  | nil => exact .nil _
  | cons hs hr ih => exact .cons ((step_iff A cs extra _ _ _).mp hs) ih

theorem acceptingTrace_iff {D : Type} [LT D] {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → D) (extra z : D) (w : List (Letter D a)) (tr : List (Configuration D q k)) :
    AcceptingTrace (automaton A) (Fin.snoc cs extra) z w tr ↔ AcceptingTrace A cs z w tr := by
  constructor
  · rintro ⟨t,hr,hf⟩; exact ⟨t,run_backward A cs extra hr,hf⟩
  · rintro ⟨t,hr,hf⟩; exact ⟨t,run_forward A cs extra hr,hf⟩

end RegisterAutomata.AppendConstant
