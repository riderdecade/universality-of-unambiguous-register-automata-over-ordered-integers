import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Computability.Partrec

/-!
Interface between the two halves of the machine part.

`Tm0Computes g` packages a single-tape Turing machine `M` (Mathlib's `Turing.TM0`)
with finitely many states `S` and tape symbols, together with the way to start it
and read its answer:

* the initial tape is the list of cells `first ++ x.map enc`, head on its first cell;
* the machine runs until it halts;
* the answer is `ans` applied to the cell immediately to the right of the head at
  the moment of halting (`L.nth 1`, where `L` is the tape from the head rightwards,
  as returned by `TM0.eval`).
-/

open Turing

structure Tm0Computes (g : List Bool → Bool) : Type 1 where
  Γ : Type
  Λ : Type
  [fin : Fintype Γ]
  [deq : DecidableEq Γ]
  [inh : Inhabited Γ]
  [inhΛ : Inhabited Λ]
  [deqΛ : DecidableEq Λ]
  M : TM0.Machine Γ Λ
  S : Finset Λ
  supports : TM0.Supports M ↑S
  first : List Γ
  enc : Bool → Γ
  ans : Γ → Bool
  correct : ∀ x : List Bool, ∃ L ∈ TM0.eval M (first ++ x.map enc), ans (L.nth 1) = g x
