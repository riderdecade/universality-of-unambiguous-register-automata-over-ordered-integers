import RegisterAutomata.PSpace.Machine.Layout

namespace RegisterAutomata.PSpace.Machine

open Turing

/-!
`Prog` is a finite-control stack program in the exact instruction language used
by `TM2.Stmt`.  Keeping this layer definitionally aligned with `FinTM2` makes
the compiler faithful by construction; structured sequencing and loops are
provided by the language layer built on top of it.
-/

structure Prog (L : Layout) where
  Label : Type
  [fintypeLabel : Fintype Label]
  [decidableEqLabel : DecidableEq Label]
  Var : Type
  [fintypeVar : Fintype Var]
  [inhabitedVar : Inhabited Var]
  main : Label
  initial : Var
  code : Label → TM2.Stmt L.Γ Label Var

attribute [instance] Prog.fintypeLabel Prog.decidableEqLabel
  Prog.fintypeVar Prog.inhabitedVar

end RegisterAutomata.PSpace.Machine
