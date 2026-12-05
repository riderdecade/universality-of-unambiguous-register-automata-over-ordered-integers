import RegisterAutomata.PSpace.Lang.Runtime.OpenFoldFrameCorrect
import RegisterAutomata.PSpace.Lang.Runtime.ListToEnv
import RegisterAutomata.PSpace.Lang.Runtime.DropValue
import RegisterAutomata.PSpace.Lang.Runtime.MoveValueToEnv
import RegisterAutomata.PSpace.Lang.Runtime.VMLayoutLift

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

/-- Drop the top value of the value stack, in the full VM layout. -/
def dropTopValueVMProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  liftDataProg P dropTopValueProg

theorem dropTopValueVM_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (value : V) (tail env : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (dropTopValueVMProg P)
      (vmBoundaryStacks P input output env (value :: tail) frames)
      (encodeV value).length =
    some (haltCfg (dropTopValueVMProg P)
      (vmBoundaryStacks P input output env tail frames)) := by
  have lifted := liftDataProg_exec P
    (dropTopValue_exec value tail input output env)
    (frames := encodeFrames P frames)
  rw [moveValueToEnv_embed_boundary P input output env (value :: tail) frames,
    moveValueToEnv_embed_boundary P input output env tail frames] at lifted
  exact lifted.1

/-- The final iteration of a fold: open the fold frame, drop both counters and
restore the saved environment. -/
def foldNextOneProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  (openFoldFrameProg P).seq
    ((dropTopValueVMProg P).seq
      ((dropTopValueVMProg P).seq (listToEnvProg P)))

theorem foldNextOne_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (current : List V) (result : V) (rest : List V)
    (index : Nat) (saved : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (foldNextOneProg P)
      (vmBoundaryStacks P input output current (result :: rest)
        (.fold index 1 saved :: frames))
      (openFoldFrameTime current index 1 saved +
        ((encodeV (.nat 1)).length +
          ((encodeV (.nat index)).length +
            (2 * (encodeValues saved).length + 3)))) =
    some (haltCfg (foldNextOneProg P)
      (vmBoundaryStacks P input output saved (result :: rest) frames)) := by
  have h1 := openFoldFrame_run P current result rest index 1 saved input output
    frames
  have h2 := dropTopValueVM_run P (.nat 1)
    (.nat index :: .list saved :: result :: rest) [] input output frames
  have h3 := dropTopValueVM_run P (.nat index)
    (.list saved :: result :: rest) [] input output frames
  have h4 : machineRun (listToEnvProg P)
      (vmBoundaryStacks P input output [] (.list saved :: result :: rest) frames)
      (2 * (encodeValues saved).length + 3) =
      some (haltCfg (listToEnvProg P)
        (vmBoundaryStacks P input output saved (result :: rest) frames)) := by
    have h := listToEnv_run P saved (encodeValues (result :: rest)) input output
      [] [] (encodeFrames P frames)
    rw [List.append_nil] at h
    rw [vmBoundary_eq_openFold, vmBoundary_eq_openFold]
    exact h
  exact machineRun_seq _ _ _ _ _ h1
    (machineRun_seq _ _ _ _ _ h2 (machineRun_seq _ _ _ _ _ h3 h4))

end RegisterAutomata.PSpace.Lang.Runtime
