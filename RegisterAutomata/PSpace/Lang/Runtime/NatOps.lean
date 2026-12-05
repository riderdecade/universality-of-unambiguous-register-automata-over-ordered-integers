import RegisterAutomata.PSpace.Lang.Runtime.ListHead
import RegisterAutomata.PSpace.Lang.Runtime.FoldInit

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

/-! Natural-number operations used by the AL programs: successor (`add n 1`),
truncated predecessor (`sub n 1`) and the zero test (`eq n 0`).  Everything else
arithmetic is written in AL as loops over these. -/

def noopProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := Unit
  Var := Unit
  main := ()
  initial := ()
  code _ := .halt

theorem noop_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (stk : Stacks (vmLayout P)) :
    machineRun (noopProg P) stk 1 = some (haltCfg (noopProg P) stk) := by
  rfl

/-! ### `add n 1` -/

def applyAddOneProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  (dropTopValueVMProg P).seq (natSuccValueProg P)

def applyAddOneTime (n : Nat) : Nat :=
  (encodeV (.nat 1)).length + natSuccValueTime n

theorem applyAddOne_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (n : Nat) (rest env : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (applyAddOneProg P)
      (vmBoundaryStacks P input output env (.nat 1 :: .nat n :: rest) frames)
      (applyAddOneTime n) =
    some (haltCfg (applyAddOneProg P)
      (vmBoundaryStacks P input output env (.nat (n + 1) :: rest) frames)) :=
  machineRun_seq _ _ _ _ _
    (dropTopValueVM_run P (.nat 1) (.nat n :: rest) env input output frames)
    (natSuccValue_run P n rest env input output frames)

/-! ### `sub n 1` -/

def applySubOneProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  (dropTopValueVMProg P).seqK
    ((natValueClassifyProg P).cond (fun v => decide (v.result = .zero))
      (noopProg P) (natPredValueProg P))

def applySubOneZeroTime : Nat :=
  (encodeV (.nat 1)).length + (natValueClassifyTime 0 + 1)

def applySubOneSuccTime (m : Nat) : Nat :=
  (encodeV (.nat 1)).length +
    (natValueClassifyTime (m + 1) + natPredValueTime m)

theorem applySubOneZero_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (rest env : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (applySubOneProg P)
      (vmBoundaryStacks P input output env (.nat 1 :: .nat 0 :: rest) frames)
      applySubOneZeroTime =
    some { l := none, var := .inr (.inr (.inl (noopProg P).initial)),
           stk := vmBoundaryStacks P input output env (.nat 0 :: rest) frames } := by
  have h1 := dropTopValueVM_run P (.nat 1) (.nat 0 :: rest) env input output frames
  have hc := natValueClassify_run P 0 rest env input output frames
  have hn := noop_run P (vmBoundaryStacks P input output env (.nat 0 :: rest) frames)
  exact machineRun_seqK _ _ _ _ _ rfl h1
    (machineRun_cond_pos _ _ _ _ _ _ _ rfl hc
      (by simp [natValueClassifySuccessCfg, natClassOf]) hn)

theorem applySubOneSucc_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (m : Nat) (rest env : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (applySubOneProg P)
      (vmBoundaryStacks P input output env (.nat 1 :: .nat (m + 1) :: rest) frames)
      (applySubOneSuccTime m) =
    some { l := none, var := .inr (.inr (.inr (natPredValueProg P).initial)),
           stk := vmBoundaryStacks P input output env (.nat m :: rest) frames } := by
  have h1 := dropTopValueVM_run P (.nat 1) (.nat (m + 1) :: rest) env input output
    frames
  have hc := natValueClassify_run P (m + 1) rest env input output frames
  have hp := natPredValue_run P m rest env input output frames
  exact machineRun_seqK _ _ _ _ _ rfl h1
    (machineRun_cond_neg _ _ _ _ _ _ _ rfl hc
      (by by_cases hm : m = 0 <;>
        simp [natValueClassifySuccessCfg, natClassOf, hm]) hp)

/-! ### `eq n 0` -/

def applyEqZeroProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  (dropTopValueVMProg P).seqK
    ((natValueClassifyProg P).cond (fun v => decide (v.result = .zero))
      ((dropTopValueVMProg P).seq (pushLitVMProg P (.nat 1)))
      ((dropTopValueVMProg P).seq (pushLitVMProg P (.nat 0))))

def applyEqZeroZeroTime : Nat :=
  (encodeV (.nat 0)).length + (natValueClassifyTime 0 +
    ((encodeV (.nat 0)).length + ((encodeV (.nat 1)).length + 1)))

def applyEqZeroPosTime (m : Nat) : Nat :=
  (encodeV (.nat 0)).length + (natValueClassifyTime (m + 1) +
    ((encodeV (.nat (m + 1))).length + ((encodeV (.nat 0)).length + 1)))

theorem applyEqZeroZero_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (rest env : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (applyEqZeroProg P)
      (vmBoundaryStacks P input output env (.nat 0 :: .nat 0 :: rest) frames)
      applyEqZeroZeroTime =
    some { l := none,
           var := .inr (.inr (.inl
             ((dropTopValueVMProg P).seq (pushLitVMProg P (.nat 1))).initial)),
           stk := vmBoundaryStacks P input output env (.nat 1 :: rest) frames } := by
  have h1 := dropTopValueVM_run P (.nat 0) (.nat 0 :: rest) env input output frames
  have hc := natValueClassify_run P 0 rest env input output frames
  have hd := dropTopValueVM_run P (.nat 0) rest env input output frames
  have hp := pushLitVM_run P (.nat 1) rest env input output frames
  exact machineRun_seqK _ _ _ _ _ rfl h1
    (machineRun_cond_pos _ _ _ _ _ _ _ rfl hc
      (by simp [natValueClassifySuccessCfg, natClassOf])
      (machineRun_seq _ _ _ _ _ hd hp))

theorem applyEqZeroPos_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (m : Nat) (rest env : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (applyEqZeroProg P)
      (vmBoundaryStacks P input output env (.nat 0 :: .nat (m + 1) :: rest) frames)
      (applyEqZeroPosTime m) =
    some { l := none,
           var := .inr (.inr (.inr
             ((dropTopValueVMProg P).seq (pushLitVMProg P (.nat 0))).initial)),
           stk := vmBoundaryStacks P input output env (.nat 0 :: rest) frames } := by
  have h1 := dropTopValueVM_run P (.nat 0) (.nat (m + 1) :: rest) env input output
    frames
  have hc := natValueClassify_run P (m + 1) rest env input output frames
  have hd := dropTopValueVM_run P (.nat (m + 1)) rest env input output frames
  have hp := pushLitVM_run P (.nat 0) rest env input output frames
  exact machineRun_seqK _ _ _ _ _ rfl h1
    (machineRun_cond_neg _ _ _ _ _ _ _ rfl hc
      (by by_cases hm : m = 0 <;>
        simp [natValueClassifySuccessCfg, natClassOf, hm])
      (machineRun_seq _ _ _ _ _ hd hp))

end RegisterAutomata.PSpace.Lang.Runtime
