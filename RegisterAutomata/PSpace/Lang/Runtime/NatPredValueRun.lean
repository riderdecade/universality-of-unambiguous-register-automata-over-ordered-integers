import RegisterAutomata.PSpace.Lang.Runtime.NatPredValueCorrect

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

def natPredValueSuccessCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (boundary : Stacks (vmLayout P)) : NatPredCfg P :=
  haltCfg (natPredValueProg P) boundary

private theorem pred_start_boundary {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (n : Nat) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    startCfg (natPredValueProg P)
        (vmBoundaryStacks P input output env (.nat (n + 1) :: rest) frames) =
      natPredCfg P (some .outer) natPredInit input output
        (encodeValues env) (encodeV (.nat (n + 1)) ++ encodeValues rest)
        [] [] [] (encodeFrames P frames) := by
  congr 3

private theorem pred_success_boundary {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (n : Nat) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    natPredValueSuccessCfg P
        (vmBoundaryStacks P input output env (.nat n :: rest) frames) =
      natPredCfg P none natPredInit input output (encodeValues env)
        (encodeV (.nat n) ++ encodeValues rest) [] [] []
        (encodeFrames P frames) := by
  congr 3

theorem natPredValue_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (n : Nat) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    machineRun (natPredValueProg P)
      (vmBoundaryStacks P input output env (.nat (n + 1) :: rest) frames)
      (natPredValueTime n) =
    some (natPredValueSuccessCfg P
      (vmBoundaryStacks P input output env (.nat n :: rest) frames)) := by
  change natPredRunFrom P
      (startCfg (natPredValueProg P)
        (vmBoundaryStacks P input output env (.nat (n + 1) :: rest) frames))
      (natPredValueTime n) = _
  rw [pred_start_boundary, pred_success_boundary]
  cases n with
  | zero =>
      simpa [natPredValueTime, encodeV, encodeNatPayload,
        RegisterAutomata.BinaryCodec.writeNat, RegisterAutomata.BinaryCodec.payload,
        RegisterAutomata.BinaryBudget.width, width_zero, width_one] using
        pred_one_run_shape P input output (encodeValues env)
          (encodeValues rest) (encodeFrames P frames)
  | succ k =>
      let n := k + 1
      obtain ⟨d, front, hwin, hpIn, hfront, hwOut, hpOut⟩ :=
        borrowPayload_canonical_front n (by simp [n])
      have hshape := pred_many_run_shape P d front hfront input output
        (encodeValues env) (encodeValues rest) (encodeFrames P frames)
      have hn : Nat.succ k = n := by simp [n]
      subst n
      rw [← hpIn] at hshape
      cases hm : (borrowPayload true front).1 <;>
        simp [hm] at hwOut hpOut <;>
        simpa [natPredValueTime, encodeV, encodeNatPayload,
          RegisterAutomata.BinaryCodec.writeNat, hwin, hpIn, hfront, hm, hwOut,
          hpOut, RegisterAutomata.BinaryCodec.payload_length,
          List.replicate_succ, List.map_append,
          List.append_assoc] using hshape

theorem natPredValue_after_halt {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (n : Nat) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    machineRun (natPredValueProg P)
      (vmBoundaryStacks P input output env (.nat (n + 1) :: rest) frames)
      (natPredValueTime n + 1) = none := by
  rw [machineRun_succ, natPredValue_run P n rest env input output frames]
  rfl

theorem natPredValue_exec {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (n : Nat) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    Exec (natPredValueProg P)
      (vmBoundaryStacks P input output env (.nat (n + 1) :: rest) frames)
      (vmBoundaryStacks P input output env (.nat n :: rest) frames)
      (natPredValueTime n)
      (total (vmLayout P)
          (vmBoundaryStacks P input output env (.nat (n + 1) :: rest) frames) +
        natPredValueTime n * (natPredValueProg P).pushBound) := by
  apply exec_of_exact_run_pushBound
  simpa [natPredValueSuccessCfg] using
    natPredValue_run P n rest env input output frames

end RegisterAutomata.PSpace.Lang.Runtime
