import RegisterAutomata.PSpace.Lang.Runtime.CoreSubsetCallDispatcher
import RegisterAutomata.PSpace.Lang.Runtime.FoldNext

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

/-- Lift a halting run of the routed microcode through the dispatcher: the
halting variable selects the next PC through the route's `haltTarget`. -/
theorem coreSubset_routed_run_via {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (R : CoreMicroRoute P pc)
    (hroute : coreMicroRoute P pc = R)
    (hsupported : CoreRoutedSupported P pc)
    (stk stk' : Stacks (vmLayout P)) (var : R.prog.Var) (next : PC P)
    (time : Nat)
    (hrun : machineRun R.prog stk time =
      some { l := none, var := var, stk := stk' })
    (hnext : R.haltTarget var = some next) :
    cfgRun (coreSubsetDispatcher P) (coreSubsetMicroStartCfg P pc stk) time =
      some { l := some (coreDispatchLabel next),
             var := coreInitialVar P next, stk := stk' } := by
  subst hroute
  have h := coreSubset_routed_cfgRun P pc time hsupported
    (startCfg (coreMicroProg P pc) stk) ⟨none, var, stk'⟩ hrun
  have hnext' : coreMicroHaltTarget P pc var = some next := hnext
  have hend : embedCoreRouteCfg P pc ⟨none, var, stk'⟩ =
      { l := some (coreDispatchLabel next), var := coreInitialVar P next,
        stk := stk' } := by
    simp only [embedCoreRouteCfg]
    rw [hnext']
  rw [hend] at h
  exact h

/-- Entering the microcode of a fold instruction. -/
theorem coreSubset_fold_dispatch_step {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P)
    (hfold : (∃ e, fetch P pc = .foldInit e) ∨ ∃ b, fetch P pc = .foldNext b)
    (input output : List Bool) (env values : List V) (frames : List (Frame P)) :
    (compile (coreSubsetDispatcher P)).step
        (coreSubsetCfg P pc input output env values frames) =
      some (coreSubsetMicroStartCfg P pc
        (vmBoundaryStacks P input output env values frames)) := by
  rw [coreSubsetMicroStartCfg_eq]
  simp only [compile_step, Turing.TM2.step, coreSubsetCfg]
  rcases hfold with ⟨e, hf⟩ | ⟨b, hf⟩ <;>
    simp [coreSubsetDispatcher, coreDispatchLabel, hf, coreInitialVar, coreMicroProg]

theorem coreSubset_fold_run_of {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P)
    (hfold : (∃ e, fetch P pc = .foldInit e) ∨ ∃ b, fetch P pc = .foldNext b)
    (hsupported : CoreRoutedSupported P pc) (R : CoreMicroRoute P pc)
    (hroute : coreMicroRoute P pc = R) (input output : List Bool)
    (env values : List V) (frames : List (Frame P)) (stk' : Stacks (vmLayout P))
    (var : R.prog.Var) (time : Nat)
    (hrun : machineRun R.prog
      (vmBoundaryStacks P input output env values frames) time =
      some { l := none, var := var, stk := stk' })
    (hnext : R.haltTarget var = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env values frames) (time + 1) =
    some { l := some (coreDispatchLabel next), var := coreInitialVar P next,
           stk := stk' } := by
  rw [core_cfgRun_succ_front,
    coreSubset_fold_dispatch_step P pc hfold input output env values frames]
  exact coreSubset_routed_run_via P pc R hroute hsupported _ stk' var next time
    hrun hnext

theorem coreMicroRoute_foldInit_eq {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (e : Nat) (hfetch : fetch P pc = .foldInit e) :
    coreMicroRoute P pc =
      { prog := foldInitProg P
        haltTarget := fun var =>
          match var with
          | .inr (.inr (.inl _)) => advance pc e
          | .inr (.inr (.inr _)) => advance pc 1
          | _ => none } := by
  simp only [coreMicroRoute, hfetch]
  rfl

theorem coreMicroRoute_foldNext_eq {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (b : Nat) (hfetch : fetch P pc = .foldNext b) :
    coreMicroRoute P pc =
      { prog := foldNextProg P
        haltTarget := fun var =>
          match var with
          | .inr (.inr (.inl _)) => advance pc 1
          | .inr (.inr (.inr _)) => retreat pc b
          | _ => none } := by
  simp only [coreMicroRoute, hfetch]
  rfl

theorem coreSubset_foldInitZero_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (e : Nat) (init : V) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P))
    (hfetch : fetch P pc = .foldInit e) (hnext : advance pc e = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env (init :: .nat 0 :: rest) frames)
      (foldInitZeroTime init + 1) =
    some (coreSubsetCfg P next input output env (init :: rest) frames) :=
  coreSubset_fold_run_of P pc next (Or.inl ⟨e, hfetch⟩)
    (Or.inr (Or.inr (Or.inl ⟨e, hfetch⟩))) _
    (coreMicroRoute_foldInit_eq P pc e hfetch) input output env _ frames _
    (.inr (.inr (.inl (dropTopValueVMProg P).initial))) _
    (foldInitZero_run P init rest env input output frames) hnext

theorem coreSubset_foldInitPos_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (e c : Nat) (init : V) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P))
    (hfetch : fetch P pc = .foldInit e) (hnext : advance pc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env (init :: .nat (c + 1) :: rest) frames)
      (foldInitPosTime c init env + 1) =
    some (coreSubsetCfg P next input output (.nat 0 :: init :: env) rest
      (.fold 0 (c + 1) env :: frames)) :=
  coreSubset_fold_run_of P pc next (Or.inl ⟨e, hfetch⟩)
    (Or.inr (Or.inr (Or.inl ⟨e, hfetch⟩))) _
    (coreMicroRoute_foldInit_eq P pc e hfetch) input output env _ frames _
    (.inr (.inr (.inr (foldInitNonzeroProg P).initial))) _
    (foldInitPos_run P c init rest env input output frames) hnext

theorem coreSubset_foldNextFinal_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (b : Nat) (current : List V) (result : V)
    (rest : List V) (index : Nat) (saved : List V) (input output : List Bool)
    (frames : List (Frame P))
    (hfetch : fetch P pc = .foldNext b) (hnext : advance pc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output current (result :: rest)
        (.fold index 1 saved :: frames))
      (foldNextOneTime current index saved + 1) =
    some (coreSubsetCfg P next input output saved (result :: rest) frames) :=
  coreSubset_fold_run_of P pc next (Or.inr ⟨b, hfetch⟩)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hfetch⟩)))) _
    (coreMicroRoute_foldNext_eq P pc b hfetch) input output current _ _ _
    (.inr (.inr (.inl (foldNextOneTailProg P).initial))) _
    (foldNextFinal_run P current result rest index saved input output frames)
    hnext

theorem coreSubset_foldNextIter_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (b : Nat) (current : List V) (result : V)
    (rest : List V) (index r : Nat) (saved : List V) (input output : List Bool)
    (frames : List (Frame P))
    (hfetch : fetch P pc = .foldNext b) (hnext : retreat pc b = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output current (result :: rest)
        (.fold index (r + 1 + 1) saved :: frames))
      (foldNextManyTime' current result index r saved + 1) =
    some (coreSubsetCfg P next input output
      (.nat (index + 1) :: result :: saved) rest
      (.fold (index + 1) (r + 1) saved :: frames)) :=
  coreSubset_fold_run_of P pc next (Or.inr ⟨b, hfetch⟩)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hfetch⟩)))) _
    (coreMicroRoute_foldNext_eq P pc b hfetch) input output current _ _ _
    (.inr (.inr (.inr (foldNextManyTailProg P).initial))) _
    (foldNextIter_run P current result rest index r saved input output frames)
    hnext

end RegisterAutomata.PSpace.Lang.Runtime
