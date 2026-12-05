import RegisterAutomata.PSpace.Lang.Value

namespace RegisterAutomata.PSpace.Lang

inductive Op
  | add | sub | mul | div | mod | eq | lt
  | nil | cons | head | tail | isNil | length | nth | append
  | succ | pred | isZero
  deriving DecidableEq, Repr

inductive Expr (F : Type)
  | var (i : ℕ)
  | lit (v : V)
  | op (o : Op) (args : List (Expr F))
  | ite (c t e : Expr F)
  | letE (e body : Expr F)
  | call (f : F) (args : List (Expr F))
  | fold (count init body : Expr F)
  deriving Repr

/-- An AL program: a finite family of functions with arities, bodies and an
entry point. -/
structure Program (F : Type) [Fintype F] [DecidableEq F] where
  arity : F → ℕ
  body : F → Expr F
  main : F

def mainCall {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (x : List Bool) : Expr F :=
  .call P.main [.lit (bitsV x)]

end RegisterAutomata.PSpace.Lang
