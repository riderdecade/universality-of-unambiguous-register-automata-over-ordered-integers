import RegisterAutomata.Statement.Encoding
import RegisterAutomata.Model.GuardCheck
import Mathlib.Computability.Partrec

namespace RegisterAutomata.PostfixGuard

/-- Zero encodes bottom; positive numbers encode ordered data ranks. -/
abbrev valueLT : LT Nat where
  lt x y := x ≠ 0 ∧ y ≠ 0 ∧ x + 1 ≤ y

def less (x y : Nat) : Bool := decide (x ≠ 0 ∧ y ≠ 0 ∧ x + 1 ≤ y)

def lookup (values : List Nat) (i : Nat) : Nat := values[i]?.getD 0

def step (values : List Nat) (stack : List Bool) (op : Instruction) : List Bool :=
  if op.1 = 0 then true :: stack
  else if op.1 = 1 then decide (lookup values op.2.1 = lookup values op.2.2) :: stack
  else if op.1 = 2 then less (lookup values op.2.1) (lookup values op.2.2) :: stack
  else if op.1 = 3 then (!stack.head?.getD false) :: stack.tail
  else if op.1 = 4 then
    (stack.tail.head?.getD false && stack.head?.getD false) :: stack.tail.tail
  else false :: stack

def run (values : List Nat) (program : List Instruction) (stack : List Bool) : List Bool :=
  program.foldl (step values) stack

abbrev valueDecidableLT : @DecidableLT Nat valueLT := fun x y => by
  change Decidable (x ≠ 0 ∧ y ≠ 0 ∧ x + 1 ≤ y)
  infer_instance

def check {k c : Nat} (constants : Fin c → Nat) (input : Nat)
    (old new : Fin k → Nat) (g : Guard k c) : Bool :=
  @Guard.check Nat valueLT inferInstance valueDecidableLT k c constants input old new g

theorem run_append (values : List Nat) (left right : List Instruction) (stack : List Bool) :
    run values (left ++ right) stack = run values right (run values left stack) := by
  exact List.foldl_append

/-- Compiled code has the same full Boolean semantics, for every initial stack.
    The slot agreement is discharged by a concrete finite layout below. -/
theorem compile_correct {k c : Nat} (slot : Term k c → Nat)
    (values : List Nat) (constants : Fin c → Nat) (input : Nat)
    (old new : Fin k → Nat)
    (hslot : ∀ t, lookup values (slot t) = t.eval constants input old new)
    (g : Guard k c) (stack : List Bool) :
    run values (compile slot g) stack = (check constants input old new g) :: stack := by
  induction g generalizing stack with
  | truth => rfl
  | equal s t => simp [compile, run, step, hslot, check, Guard.check]
  | less s t =>
    change less (lookup values (slot s)) (lookup values (slot t)) :: stack =
      decide (And (Not (s.eval constants input old new = 0))
        (And (Not (t.eval constants input old new = 0))
        (s.eval constants input old new + 1 <= t.eval constants input old new))) :: stack
    rw [hslot, hslot]
    rfl
  | neg g ih =>
    rw [compile, run_append, ih]
    simp [run, step, check, Guard.check]
  | conj g h ihg ihh =>
    rw [compile, run_append, run_append, ihg, ihh]
    simp [run, step, check, Guard.check]

def layout {k c : Nat} (constants : Fin c → Nat) (input : Nat)
    (old new : Fin k → Nat) : List Nat :=
  [input] ++ List.ofFn old ++ List.ofFn new ++ List.ofFn constants

theorem layout_slots {k c : Nat} (constants : Fin c → Nat) (input : Nat)
    (old new : Fin k → Nat) (t : Term k c) :
    lookup (layout constants input old new) (slots t) = t.eval constants input old new := by
  cases t with
  | input => simp [lookup, layout, slots, Term.eval]
  | old i =>
    simp [lookup, layout, slots, Term.eval, Nat.add_comm 1,
      List.getElem?_append, i.isLt]
  | new i =>
    have h : 1+k+i.val = (k+i.val)+1 := by omega
    simp [lookup, layout, slots, Term.eval, h, List.getElem?_append, i.isLt]
  | constant i =>
    have h : 1+k+k+i.val = (k+k+i.val)+1 := by omega
    have h1 : ¬k+k+i.val < k := by omega
    have h2 : k+k+i.val-k = k+i.val := by omega
    simp [lookup, layout, slots, Term.eval, h, List.getElem?_append, h1, h2, i.isLt]

theorem concrete_compile_correct {k c : Nat} (constants : Fin c → Nat) (input : Nat)
    (old new : Fin k → Nat) (g : Guard k c) (stack : List Bool) :
    run (layout constants input old new) (compile slots g) stack =
      (check constants input old new g) :: stack :=
  compile_correct slots _ constants input old new (layout_slots constants input old new) g stack

end RegisterAutomata.PostfixGuard
