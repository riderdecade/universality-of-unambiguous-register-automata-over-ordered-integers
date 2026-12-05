import RegisterAutomata.PSpace.Lang.Runtime.ClearEnv
import RegisterAutomata.PSpace.Lang.Runtime.MoveValueToEnv
import RegisterAutomata.PSpace.Machine.Seq

namespace RegisterAutomata.PSpace.Lang.Runtime

open RegisterAutomata.PSpace.Machine

/-- Static call-entry microcode: clear the old environment, then move exactly
`arity` values from the value stack into the new environment. -/
def installArgsProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Nat → Prog (vmLayout P)
  | 0 => clearEnvProg P
  | arity + 1 => Prog.seq (installArgsProg P arity) (moveValueToEnvProg P)

def moveArgTime (value : V) : Nat :=
  2 * (encodeV value).length + 1

/-- Exact time for installing a concrete argument list. -/
def installArgsTime (oldEnv args : List V) : Nat :=
  (encodeValues oldEnv).length + 1 + (args.map moveArgTime).sum

/-- The phasewise uniform space bound produced by repeated `Exec.seq`. -/
def installArgsSpace {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : (args rest oldEnv : List V) →
      (input output : List Bool) → List (Frame P) → Nat
  | [], rest, oldEnv, input, output, frames =>
      total (vmLayout P)
        (vmBoundaryStacks P input output oldEnv rest frames)
  | value :: args, rest, oldEnv, input, output, frames =>
      max
        (installArgsSpace P args (value :: rest) oldEnv input output frames)
        (total (vmLayout P)
            (vmBoundaryStacks P input output args (value :: rest) frames) +
          moveArgTime value)

theorem installArgs_exec {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (arity : Nat) (args : List V) (length_eq : args.length = arity)
    (rest oldEnv : List V) (input output : List Bool) (frames : List (Frame P)) :
    Exec (installArgsProg P arity)
      (vmBoundaryStacks P input output oldEnv (args.reverse ++ rest) frames)
      (vmBoundaryStacks P input output args rest frames)
      (installArgsTime oldEnv args)
      (installArgsSpace P args rest oldEnv input output frames) := by
  induction args generalizing arity rest with
  | nil =>
      have harity : arity = 0 := by simpa using length_eq.symm
      subst arity
      simpa [installArgsProg, installArgsTime, installArgsSpace] using
        clearEnv_exec P input output oldEnv rest frames
  | cons value args ih =>
      cases arity with
      | zero => simp at length_eq
      | succ arity =>
          have hargs : args.length = arity := by simpa using Nat.succ.inj length_eq
          have hprefix := ih arity hargs (value :: rest)
          have hfinal := moveValueToEnvProg_exec P value rest args input output frames
          have combined := Exec.seq hprefix hfinal
          simpa [installArgsProg, installArgsTime, installArgsSpace, moveArgTime,
            List.reverse_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm,
            Nat.add_left_comm] using combined

theorem installArgs_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (arity : Nat) (args : List V) (length_eq : args.length = arity)
    (rest oldEnv : List V) (input output : List Bool) (frames : List (Frame P)) :
    machineRun (installArgsProg P arity)
      (vmBoundaryStacks P input output oldEnv (args.reverse ++ rest) frames)
      (installArgsTime oldEnv args) =
    some (haltCfg (installArgsProg P arity)
      (vmBoundaryStacks P input output args rest frames)) :=
  (installArgs_exec P arity args length_eq rest oldEnv input output frames).1

theorem installArgs_after_halt {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (arity : Nat) (args : List V) (length_eq : args.length = arity)
    (rest oldEnv : List V) (input output : List Bool) (frames : List (Frame P)) :
    machineRun (installArgsProg P arity)
      (vmBoundaryStacks P input output oldEnv (args.reverse ++ rest) frames)
      (installArgsTime oldEnv args + 1) = none := by
  rw [machineRun_succ,
    installArgs_run P arity args length_eq rest oldEnv input output frames]
  rfl

end RegisterAutomata.PSpace.Lang.Runtime
