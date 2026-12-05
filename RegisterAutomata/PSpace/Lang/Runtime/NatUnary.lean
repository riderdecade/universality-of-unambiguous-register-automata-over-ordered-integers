import RegisterAutomata.PSpace.Lang.Runtime.NatOps

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

/-! Unary natural-number operations `succ`, `pred` (truncated) and `isZero`.
They take their operand from the top of the value stack and need no assumption
about the shape of the program. -/

/-! ### `succ` -/

def applySuccProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  natSuccValueProg P

theorem applySucc_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (n : Nat) (rest env : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (applySuccProg P)
      (vmBoundaryStacks P input output env (.nat n :: rest) frames)
      (natSuccValueTime n) =
    some (haltCfg (applySuccProg P)
      (vmBoundaryStacks P input output env (.nat (n + 1) :: rest) frames)) :=
  natSuccValue_run P n rest env input output frames

/-! ### `pred` -/

def applyPredProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  (natValueClassifyProg P).cond (fun v => decide (v.result = .zero))
    (noopProg P) (natPredValueProg P)

def applyPredZeroTime : Nat := natValueClassifyTime 0 + 1

def applyPredSuccTime (m : Nat) : Nat :=
  natValueClassifyTime (m + 1) + natPredValueTime m

theorem applyPredZero_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (rest env : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (applyPredProg P)
      (vmBoundaryStacks P input output env (.nat 0 :: rest) frames)
      applyPredZeroTime =
    some { l := none, var := .inr (.inl (noopProg P).initial),
           stk := vmBoundaryStacks P input output env (.nat 0 :: rest) frames } := by
  have hc := natValueClassify_run P 0 rest env input output frames
  have hn := noop_run P (vmBoundaryStacks P input output env (.nat 0 :: rest) frames)
  exact machineRun_cond_pos _ _ _ _ _ _ _ rfl hc
    (by simp [natValueClassifySuccessCfg, natClassOf]) hn

theorem applyPredSucc_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (m : Nat) (rest env : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (applyPredProg P)
      (vmBoundaryStacks P input output env (.nat (m + 1) :: rest) frames)
      (applyPredSuccTime m) =
    some { l := none, var := .inr (.inr (natPredValueProg P).initial),
           stk := vmBoundaryStacks P input output env (.nat m :: rest) frames } := by
  have hc := natValueClassify_run P (m + 1) rest env input output frames
  have hp := natPredValue_run P m rest env input output frames
  exact machineRun_cond_neg _ _ _ _ _ _ _ rfl hc
    (by by_cases hm : m = 0 <;>
      simp [natValueClassifySuccessCfg, natClassOf, hm]) hp

/-! ### `isZero` -/

def applyIsZeroProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  (natValueClassifyProg P).cond (fun v => decide (v.result = .zero))
    ((dropTopValueVMProg P).seq (pushLitVMProg P (.nat 1)))
    ((dropTopValueVMProg P).seq (pushLitVMProg P (.nat 0)))

def applyIsZeroZeroTime : Nat :=
  natValueClassifyTime 0 + ((encodeV (.nat 0)).length + ((encodeV (.nat 1)).length + 1))

def applyIsZeroPosTime (m : Nat) : Nat :=
  natValueClassifyTime (m + 1) +
    ((encodeV (.nat (m + 1))).length + ((encodeV (.nat 0)).length + 1))

theorem applyIsZeroZero_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (rest env : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (applyIsZeroProg P)
      (vmBoundaryStacks P input output env (.nat 0 :: rest) frames)
      applyIsZeroZeroTime =
    some { l := none,
           var := .inr (.inl
             ((dropTopValueVMProg P).seq (pushLitVMProg P (.nat 1))).initial),
           stk := vmBoundaryStacks P input output env (.nat 1 :: rest) frames } := by
  have hc := natValueClassify_run P 0 rest env input output frames
  have hd := dropTopValueVM_run P (.nat 0) rest env input output frames
  have hp := pushLitVM_run P (.nat 1) rest env input output frames
  exact machineRun_cond_pos _ _ _ _ _ _ _ rfl hc
    (by simp [natValueClassifySuccessCfg, natClassOf])
    (machineRun_seq _ _ _ _ _ hd hp)

theorem applyIsZeroPos_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (m : Nat) (rest env : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (applyIsZeroProg P)
      (vmBoundaryStacks P input output env (.nat (m + 1) :: rest) frames)
      (applyIsZeroPosTime m) =
    some { l := none,
           var := .inr (.inr
             ((dropTopValueVMProg P).seq (pushLitVMProg P (.nat 0))).initial),
           stk := vmBoundaryStacks P input output env (.nat 0 :: rest) frames } := by
  have hc := natValueClassify_run P (m + 1) rest env input output frames
  have hd := dropTopValueVM_run P (.nat (m + 1)) rest env input output frames
  have hp := pushLitVM_run P (.nat 0) rest env input output frames
  exact machineRun_cond_neg _ _ _ _ _ _ _ rfl hc
    (by by_cases hm : m = 0 <;>
      simp [natValueClassifySuccessCfg, natClassOf, hm])
    (machineRun_seq _ _ _ _ _ hd hp)

end RegisterAutomata.PSpace.Lang.Runtime
