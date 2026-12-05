import RegisterAutomata.PSpace.Lang.Runtime.SaveCallFrame
import RegisterAutomata.PSpace.Lang.Runtime.InstallArgs
import RegisterAutomata.PSpace.Machine.Seq

namespace RegisterAutomata.PSpace.Lang.Runtime

open RegisterAutomata.PSpace.Machine

/-- Static call-entry microcode: save the caller frame, then replace the
environment by exactly `arity` arguments from the value stack. -/
def callEntryProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (arity : Nat) : Prog (vmLayout P) :=
  Prog.seq (saveCallFrameProg P returnPC) (installArgsProg P arity)

/-- Exact time of call entry for a concrete old environment and argument list. -/
def callEntryTime (oldEnv args : List V) : Nat :=
  saveCallFrameTime oldEnv + installArgsTime oldEnv args

/-- The exact phasewise `Exec.seq` space certificate for call entry. -/
def callEntrySpace {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (args rest oldEnv : List V)
    (input output : List Bool) (frames : List (Frame P)) : Nat :=
  max
    (total (vmLayout P)
        (vmBoundaryStacks P input output oldEnv (args.reverse ++ rest) frames) +
      3 * saveCallFrameTime oldEnv)
    (installArgsSpace P args rest oldEnv input output
      (.call returnPC oldEnv :: frames))

theorem callEntry_exec {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (arity : Nat) (args : List V)
    (length_eq : args.length = arity) (rest oldEnv : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    Exec (callEntryProg P returnPC arity)
      (vmBoundaryStacks P input output oldEnv (args.reverse ++ rest) frames)
      (vmBoundaryStacks P input output args rest
        (.call returnPC oldEnv :: frames))
      (callEntryTime oldEnv args)
      (callEntrySpace P returnPC args rest oldEnv input output frames) := by
  have hsave := saveCallFrame_exec P returnPC input output oldEnv
    (args.reverse ++ rest) frames
  have hargs := installArgs_exec P arity args length_eq rest oldEnv input output
    (.call returnPC oldEnv :: frames)
  simpa [callEntryProg, callEntryTime, callEntrySpace] using Exec.seq hsave hargs

theorem callEntry_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (arity : Nat) (args : List V)
    (length_eq : args.length = arity) (rest oldEnv : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    machineRun (callEntryProg P returnPC arity)
      (vmBoundaryStacks P input output oldEnv (args.reverse ++ rest) frames)
      (callEntryTime oldEnv args) =
    some (haltCfg (callEntryProg P returnPC arity)
      (vmBoundaryStacks P input output args rest
        (.call returnPC oldEnv :: frames))) :=
  (callEntry_exec P returnPC arity args length_eq rest oldEnv input output frames).1

theorem callEntry_after_halt {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (arity : Nat) (args : List V)
    (length_eq : args.length = arity) (rest oldEnv : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    machineRun (callEntryProg P returnPC arity)
      (vmBoundaryStacks P input output oldEnv (args.reverse ++ rest) frames)
      (callEntryTime oldEnv args + 1) = none := by
  rw [machineRun_succ,
    callEntry_run P returnPC arity args length_eq rest oldEnv input output frames]
  rfl

end RegisterAutomata.PSpace.Lang.Runtime
