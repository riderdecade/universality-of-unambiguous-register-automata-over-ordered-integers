import RegisterAutomata.PSpace.Lang.Runtime.CoreSubsetFold
import RegisterAutomata.PSpace.Lang.Runtime.NatUnary
import RegisterAutomata.PSpace.Lang.Runtime.ListTail

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

/-- The list and natural-number operations that have microcode. -/
def CoreOpEntry {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) : Prop :=
  fetch P pc = .apply .tail 1 ∨ fetch P pc = .apply .head 1 ∨
    fetch P pc = .apply .cons 2 ∨ fetch P pc = .apply .add 2 ∨
      fetch P pc = .apply .sub 2 ∨ fetch P pc = .apply .eq 2 ∨
        fetch P pc = .apply .succ 1 ∨ fetch P pc = .apply .pred 1 ∨
          fetch P pc = .apply .isZero 1

theorem coreOpEntry_routed {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (h : CoreOpEntry P pc) :
    CoreRoutedSupported P pc := by
  rcases h with hf | hf | hf | hf | hf | hf | hf | hf | hf <;>
    simp [CoreRoutedSupported, hf]

theorem coreSubset_op_dispatch_step {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (hop : CoreOpEntry P pc)
    (input output : List Bool) (env values : List V) (frames : List (Frame P)) :
    (compile (coreSubsetDispatcher P)).step
        (coreSubsetCfg P pc input output env values frames) =
      some (coreSubsetMicroStartCfg P pc
        (vmBoundaryStacks P input output env values frames)) := by
  rw [coreSubsetMicroStartCfg_eq]
  simp only [compile_step, Turing.TM2.step, coreSubsetCfg]
  rcases hop with hf | hf | hf | hf | hf | hf | hf | hf | hf <;>
    simp [coreSubsetDispatcher, coreDispatchLabel, hf, coreInitialVar,
      coreMicroProg]

theorem coreSubset_op_run_of {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (hop : CoreOpEntry P pc)
    (R : CoreMicroRoute P pc) (hroute : coreMicroRoute P pc = R)
    (input output : List Bool) (env values : List V) (frames : List (Frame P))
    (stk' : Stacks (vmLayout P)) (var : R.prog.Var) (time : Nat)
    (hrun : machineRun R.prog
      (vmBoundaryStacks P input output env values frames) time =
      some { l := none, var := var, stk := stk' })
    (hnext : R.haltTarget var = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env values frames) (time + 1) =
    some { l := some (coreDispatchLabel next), var := coreInitialVar P next,
           stk := stk' } := by
  rw [core_cfgRun_succ_front,
    coreSubset_op_dispatch_step P pc hop input output env values frames]
  exact coreSubset_routed_run_via P pc R hroute (coreOpEntry_routed P pc hop) _
    stk' var next time hrun hnext

theorem coreMicroRoute_applyTail_eq {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (hfetch : fetch P pc = .apply .tail 1) :
    coreMicroRoute P pc =
      { prog := applyTailProg P, haltTarget := fun _ => advance pc 1 } := by
  simp only [coreMicroRoute, hfetch]

theorem coreMicroRoute_applyHead_eq {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (hfetch : fetch P pc = .apply .head 1) :
    coreMicroRoute P pc =
      { prog := applyHeadProg P, haltTarget := fun _ => advance pc 1 } := by
  simp only [coreMicroRoute, hfetch]

theorem coreMicroRoute_applyCons_eq {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (hfetch : fetch P pc = .apply .cons 2) :
    coreMicroRoute P pc =
      { prog := applyConsProg P, haltTarget := fun _ => advance pc 1 } := by
  simp only [coreMicroRoute, hfetch]

theorem coreMicroRoute_applyAdd_eq {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (hfetch : fetch P pc = .apply .add 2) :
    coreMicroRoute P pc =
      { prog := applyAddOneProg P, haltTarget := fun _ => advance pc 1 } := by
  simp only [coreMicroRoute, hfetch]

theorem coreMicroRoute_applySub_eq {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (hfetch : fetch P pc = .apply .sub 2) :
    coreMicroRoute P pc =
      { prog := applySubOneProg P, haltTarget := fun _ => advance pc 1 } := by
  simp only [coreMicroRoute, hfetch]

theorem coreMicroRoute_applyEq_eq {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (hfetch : fetch P pc = .apply .eq 2) :
    coreMicroRoute P pc =
      { prog := applyEqZeroProg P, haltTarget := fun _ => advance pc 1 } := by
  simp only [coreMicroRoute, hfetch]

theorem coreSubset_applyTailNonempty_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (a : V) (xs rest env : List V)
    (input output : List Bool) (frames : List (Frame P))
    (hfetch : fetch P pc = .apply .tail 1) (hnext : advance pc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env (.list (a :: xs) :: rest) frames)
      (applyTailNonemptyTime a + 1) =
    some (coreSubsetCfg P next input output env (.list xs :: rest) frames) :=
  coreSubset_op_run_of P pc next (Or.inl hfetch) _
    (coreMicroRoute_applyTail_eq P pc hfetch) input output env _ frames _
    (.inr (.inr
      ((moveValueToScratchProg P .copy).seq
        ((clearCopyProg P).seq (pushValuesTokProg P .listOpen))).initial)) _
    (applyTailNonempty_run P a xs rest env input output frames) hnext

theorem coreSubset_applyTailEmpty_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P))
    (hfetch : fetch P pc = .apply .tail 1) (hnext : advance pc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env (.list [] :: rest) frames)
      (applyTailEmptyTime + 1) =
    some (coreSubsetCfg P next input output env (.list [] :: rest) frames) :=
  coreSubset_op_run_of P pc next (Or.inl hfetch) _
    (coreMicroRoute_applyTail_eq P pc hfetch) input output env _ frames _
    (.inr (.inl (pushValuesTokProg P .listOpen).initial)) _
    (applyTailEmpty_run P rest env input output frames) hnext

theorem coreSubset_applyHead_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (a : V) (xs rest env : List V)
    (input output : List Bool) (frames : List (Frame P))
    (hfetch : fetch P pc = .apply .head 1) (hnext : advance pc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env (.list (a :: xs) :: rest) frames)
      (applyHeadTime a xs + 1) =
    some (coreSubsetCfg P next input output env (a :: rest) frames) :=
  coreSubset_op_run_of P pc next (Or.inr (Or.inl hfetch)) _
    (coreMicroRoute_applyHead_eq P pc hfetch) input output env _ frames _
    (applyHeadProg P).initial _
    (applyHead_run P a xs rest env input output frames) hnext

theorem coreSubset_applyCons_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (a : V) (xs rest env : List V)
    (input output : List Bool) (frames : List (Frame P))
    (hfetch : fetch P pc = .apply .cons 2) (hnext : advance pc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env (.list xs :: a :: rest) frames)
      (applyConsTime xs a + 1) =
    some (coreSubsetCfg P next input output env (.list (a :: xs) :: rest) frames) :=
  coreSubset_op_run_of P pc next (Or.inr (Or.inr (Or.inl hfetch))) _
    (coreMicroRoute_applyCons_eq P pc hfetch) input output env _ frames _
    (applyConsProg P).initial _
    (applyCons_run P a xs rest env input output frames) hnext

theorem coreSubset_applyAddOne_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (n : Nat) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P))
    (hfetch : fetch P pc = .apply .add 2) (hnext : advance pc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env (.nat 1 :: .nat n :: rest) frames)
      (applyAddOneTime n + 1) =
    some (coreSubsetCfg P next input output env (.nat (n + 1) :: rest) frames) :=
  coreSubset_op_run_of P pc next (Or.inr (Or.inr (Or.inr (Or.inl hfetch)))) _
    (coreMicroRoute_applyAdd_eq P pc hfetch) input output env _ frames _
    (applyAddOneProg P).initial _
    (applyAddOne_run P n rest env input output frames) hnext

theorem coreSubset_applySubOneZero_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P))
    (hfetch : fetch P pc = .apply .sub 2) (hnext : advance pc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env (.nat 1 :: .nat 0 :: rest) frames)
      (applySubOneZeroTime + 1) =
    some (coreSubsetCfg P next input output env (.nat 0 :: rest) frames) :=
  coreSubset_op_run_of P pc next
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfetch))))) _
    (coreMicroRoute_applySub_eq P pc hfetch) input output env _ frames _
    (.inr (.inr (.inl (noopProg P).initial))) _
    (applySubOneZero_run P rest env input output frames) hnext

theorem coreSubset_applySubOneSucc_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (m : Nat) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P))
    (hfetch : fetch P pc = .apply .sub 2) (hnext : advance pc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env (.nat 1 :: .nat (m + 1) :: rest) frames)
      (applySubOneSuccTime m + 1) =
    some (coreSubsetCfg P next input output env (.nat m :: rest) frames) :=
  coreSubset_op_run_of P pc next
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfetch))))) _
    (coreMicroRoute_applySub_eq P pc hfetch) input output env _ frames _
    (.inr (.inr (.inr (natPredValueProg P).initial))) _
    (applySubOneSucc_run P m rest env input output frames) hnext

theorem coreSubset_applyEqZeroZero_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P))
    (hfetch : fetch P pc = .apply .eq 2) (hnext : advance pc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env (.nat 0 :: .nat 0 :: rest) frames)
      (applyEqZeroZeroTime + 1) =
    some (coreSubsetCfg P next input output env (.nat 1 :: rest) frames) :=
  coreSubset_op_run_of P pc next
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfetch)))))) _
    (coreMicroRoute_applyEq_eq P pc hfetch) input output env _ frames _
    (.inr (.inr (.inl
      ((dropTopValueVMProg P).seq (pushLitVMProg P (.nat 1))).initial))) _
    (applyEqZeroZero_run P rest env input output frames) hnext

theorem coreSubset_applyEqZeroPos_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (m : Nat) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P))
    (hfetch : fetch P pc = .apply .eq 2) (hnext : advance pc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env (.nat 0 :: .nat (m + 1) :: rest) frames)
      (applyEqZeroPosTime m + 1) =
    some (coreSubsetCfg P next input output env (.nat 0 :: rest) frames) :=
  coreSubset_op_run_of P pc next
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfetch)))))) _
    (coreMicroRoute_applyEq_eq P pc hfetch) input output env _ frames _
    (.inr (.inr (.inr
      ((dropTopValueVMProg P).seq (pushLitVMProg P (.nat 0))).initial))) _
    (applyEqZeroPos_run P m rest env input output frames) hnext

theorem coreMicroRoute_applySucc_eq {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (hfetch : fetch P pc = .apply .succ 1) :
    coreMicroRoute P pc =
      { prog := applySuccProg P, haltTarget := fun _ => advance pc 1 } := by
  simp only [coreMicroRoute, hfetch]

theorem coreMicroRoute_applyPred_eq {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (hfetch : fetch P pc = .apply .pred 1) :
    coreMicroRoute P pc =
      { prog := applyPredProg P, haltTarget := fun _ => advance pc 1 } := by
  simp only [coreMicroRoute, hfetch]

theorem coreMicroRoute_applyIsZero_eq {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (hfetch : fetch P pc = .apply .isZero 1) :
    coreMicroRoute P pc =
      { prog := applyIsZeroProg P, haltTarget := fun _ => advance pc 1 } := by
  simp only [coreMicroRoute, hfetch]

theorem coreSubset_applySucc_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (n : Nat) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P))
    (hfetch : fetch P pc = .apply .succ 1) (hnext : advance pc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env (.nat n :: rest) frames)
      (natSuccValueTime n + 1) =
    some (coreSubsetCfg P next input output env (.nat (n + 1) :: rest) frames) :=
  coreSubset_op_run_of P pc next
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfetch))))))) _
    (coreMicroRoute_applySucc_eq P pc hfetch) input output env _ frames _
    (applySuccProg P).initial _
    (applySucc_run P n rest env input output frames) hnext

theorem coreSubset_applyPredZero_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P))
    (hfetch : fetch P pc = .apply .pred 1) (hnext : advance pc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env (.nat 0 :: rest) frames)
      (applyPredZeroTime + 1) =
    some (coreSubsetCfg P next input output env (.nat 0 :: rest) frames) :=
  coreSubset_op_run_of P pc next
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfetch)))))))) _
    (coreMicroRoute_applyPred_eq P pc hfetch) input output env _ frames _
    (.inr (.inl (noopProg P).initial)) _
    (applyPredZero_run P rest env input output frames) hnext

theorem coreSubset_applyPredSucc_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (m : Nat) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P))
    (hfetch : fetch P pc = .apply .pred 1) (hnext : advance pc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env (.nat (m + 1) :: rest) frames)
      (applyPredSuccTime m + 1) =
    some (coreSubsetCfg P next input output env (.nat m :: rest) frames) :=
  coreSubset_op_run_of P pc next
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfetch)))))))) _
    (coreMicroRoute_applyPred_eq P pc hfetch) input output env _ frames _
    (.inr (.inr (natPredValueProg P).initial)) _
    (applyPredSucc_run P m rest env input output frames) hnext

theorem coreSubset_applyIsZeroZero_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P))
    (hfetch : fetch P pc = .apply .isZero 1) (hnext : advance pc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env (.nat 0 :: rest) frames)
      (applyIsZeroZeroTime + 1) =
    some (coreSubsetCfg P next input output env (.nat 1 :: rest) frames) :=
  coreSubset_op_run_of P pc next
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hfetch)))))))) _
    (coreMicroRoute_applyIsZero_eq P pc hfetch) input output env _ frames _
    (.inr (.inl ((dropTopValueVMProg P).seq (pushLitVMProg P (.nat 1))).initial)) _
    (applyIsZeroZero_run P rest env input output frames) hnext

theorem coreSubset_applyIsZeroPos_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (m : Nat) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P))
    (hfetch : fetch P pc = .apply .isZero 1) (hnext : advance pc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env (.nat (m + 1) :: rest) frames)
      (applyIsZeroPosTime m + 1) =
    some (coreSubsetCfg P next input output env (.nat 0 :: rest) frames) :=
  coreSubset_op_run_of P pc next
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hfetch)))))))) _
    (coreMicroRoute_applyIsZero_eq P pc hfetch) input output env _ frames _
    (.inr (.inr ((dropTopValueVMProg P).seq (pushLitVMProg P (.nat 0))).initial)) _
    (applyIsZeroPos_run P m rest env input output frames) hnext

end RegisterAutomata.PSpace.Lang.Runtime
