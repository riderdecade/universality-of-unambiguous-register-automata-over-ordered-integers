import RegisterAutomata.PSpace.Lang.Runtime.AllowedExpr

namespace RegisterAutomata.PSpace.Lang

/-- Big-step evaluation of an AL program whose instructions all have verified
microcode.  `t` is the source time and `sp` the peak source space (see
`BigStep.lean`). -/
def Eval {F : Type} [Fintype F] [DecidableEq F] (P : Program F)
    (env : List V) (e : Expr F) (v : V) (t sp : ℕ) : Prop :=
  Runtime.AllowedProgram P ∧ SourceEval P env e v t sp

end RegisterAutomata.PSpace.Lang
