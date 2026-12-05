import RegisterAutomata.PSpace.Lang.Runtime.SaveLetFrame
import RegisterAutomata.PSpace.Lang.Runtime.MoveValueToEnv
import RegisterAutomata.PSpace.Machine.Seq

namespace RegisterAutomata.PSpace.Lang.Runtime

open RegisterAutomata.PSpace.Machine

/-- Finite, input-independent microcode for entering a let body: first save the
current environment in a let frame, then move the top value into the new
environment. -/
def enterLetProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  Prog.seq (saveLetFrameProg P) (moveValueToEnvProg P)

/-- Exact running time of `enterLetProg`. -/
def enterLetTime (env : List V) (value : V) : Nat :=
  (3 * (encodeValues env).length + 4) +
    (2 * (encodeV value).length + 1)

/-- A uniform stack-cell bound for the two phases of entering a let body. -/
def enterLetSpace {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (value : V) (tail env : List V)
    (input output : List Bool) (frames : List (Frame P)) : Nat :=
  max
    (total (vmLayout P)
        (vmBoundaryStacks P input output env (value :: tail) frames) +
      2 * (3 * (encodeValues env).length + 4))
    (total (vmLayout P)
        (vmBoundaryStacks P input output env (value :: tail) (.letE env :: frames)) +
      (2 * (encodeV value).length + 1))

theorem enterLet_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (value : V) (tail env : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    machineRun (enterLetProg P)
      (vmBoundaryStacks P input output env (value :: tail) frames)
      (enterLetTime env value) =
    some (haltCfg (enterLetProg P)
      (vmBoundaryStacks P input output (value :: env) tail
        (.letE env :: frames))) := by
  unfold enterLetProg enterLetTime
  exact machineRun_seq (saveLetFrameProg P) (moveValueToEnvProg P)
    (vmBoundaryStacks P input output env (value :: tail) frames)
    (vmBoundaryStacks P input output env (value :: tail) (.letE env :: frames))
    (vmBoundaryStacks P input output (value :: env) tail (.letE env :: frames))
    (saveLetFrame_run P input output env (value :: tail) frames)
    (moveValueToEnvProg_run P value tail env input output (.letE env :: frames))

theorem enterLet_exec {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (value : V) (tail env : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    Exec (enterLetProg P)
      (vmBoundaryStacks P input output env (value :: tail) frames)
      (vmBoundaryStacks P input output (value :: env) tail
        (.letE env :: frames))
      (enterLetTime env value)
      (enterLetSpace P value tail env input output frames) := by
  unfold enterLetProg enterLetTime enterLetSpace
  exact Exec.seq
    (saveLetFrame_exec P input output env (value :: tail) frames)
    (moveValueToEnvProg_exec P value tail env input output (.letE env :: frames))

theorem enterLet_after_halt {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (value : V) (tail env : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    machineRun (enterLetProg P)
      (vmBoundaryStacks P input output env (value :: tail) frames)
      (enterLetTime env value + 1) = none := by
  rw [machineRun_succ, enterLet_run]
  rfl

end RegisterAutomata.PSpace.Lang.Runtime
