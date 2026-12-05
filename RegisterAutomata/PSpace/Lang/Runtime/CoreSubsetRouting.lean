import RegisterAutomata.PSpace.Lang.Runtime.CoreSubsetDispatcher

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

def embedCoreRouteCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) :
    (compile (coreMicroProg P pc)).Cfg →
      TM2.Cfg (vmLayout P).Γ (CoreSubsetLabel P) (CoreVar P)
  | ⟨some label, var, stk⟩ =>
      ⟨some (coreMicroLabel ⟨pc, label⟩), .inl ⟨pc, var⟩, stk⟩
  | ⟨none, var, stk⟩ =>
      match coreMicroHaltTarget P pc var with
      | some next => ⟨some (coreDispatchLabel next), coreInitialVar P next, stk⟩
      | none => ⟨some coreFailLabel, .inr none, stk⟩

def coreSubsetMicroStartCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (stk : Stacks (vmLayout P)) :
    TM2.Cfg (vmLayout P).Γ (CoreSubsetLabel P) (CoreVar P) :=
  embedCoreRouteCfg P pc (startCfg (coreMicroProg P pc) stk)

@[simp] theorem coreSubsetMicroStartCfg_eq
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (stk : Stacks (vmLayout P)) :
    coreSubsetMicroStartCfg P pc stk =
      { l := some (coreMicroLabel ⟨pc, (coreMicroProg P pc).main⟩)
        var := .inl ⟨pc, (coreMicroProg P pc).initial⟩
        stk := stk } := by
  rfl

private theorem stepAux_liftCoreStmtRoute {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (pc : PC P)
    (stmt : TM2.Stmt (vmLayout P).Γ (coreMicroProg P pc).Label
      (coreMicroProg P pc).Var)
    (var : (coreMicroProg P pc).Var) (stk : Stacks (vmLayout P)) :
    TM2.stepAux
        (liftCoreStmtRoute P pc (coreMicroHaltTarget P pc) stmt)
        (.inl ⟨pc, var⟩) stk =
      embedCoreRouteCfg P pc (TM2.stepAux stmt var stk) := by
  induction stmt generalizing var stk with
  | push key value rest ih =>
      simp only [liftCoreStmtRoute, Turing.TM2.stepAux, coreVarAt_self]
      convert ih var (Function.update stk key (value var :: stk key)) using 1
      congr
  | peek key update rest ih =>
      simp only [liftCoreStmtRoute, Turing.TM2.stepAux, coreVarAt_self]
      convert ih (update var (stk key).head?) stk using 1
      congr
  | pop key update rest ih =>
      simp only [liftCoreStmtRoute, Turing.TM2.stepAux, coreVarAt_self]
      convert ih (update var (stk key).head?)
        (Function.update stk key (stk key).tail) using 1
      congr
  | load update rest ih =>
      simpa [liftCoreStmtRoute, Turing.TM2.stepAux] using ih (update var) stk
  | branch test yes no ihYes ihNo =>
      cases htest : test var <;>
        simp [liftCoreStmtRoute, Turing.TM2.stepAux, htest, ihYes, ihNo]
  | goto rest =>
      simp [liftCoreStmtRoute, Turing.TM2.stepAux, embedCoreRouteCfg]
  | halt =>
      simp only [liftCoreStmtRoute, Turing.TM2.stepAux, coreVarAt_self,
        coreRouteVar, coreRouteLabel]
      cases htarget : coreMicroHaltTarget P pc var <;>
        simp [htarget, embedCoreRouteCfg, coreInitialVar]

private theorem core_route_step {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P)
    (hsupported : CoreRoutedSupported P pc)
    {cfg out : (compile (coreMicroProg P pc)).Cfg}
    (hstep : (compile (coreMicroProg P pc)).step cfg = some out) :
    (compile (coreSubsetDispatcher P)).step (embedCoreRouteCfg P pc cfg) =
      some (embedCoreRouteCfg P pc out) := by
  rcases cfg with ⟨label, var, stk⟩
  cases label with
  | none => simp [Turing.TM2.step] at hstep
  | some label =>
      simp only [compile_step, Turing.TM2.step, embedCoreRouteCfg]
      have hout := Option.some.inj hstep
      subst out
      rcases hsupported with ⟨fn, arity, returnPC, hfetch, hnext, harity⟩ |
        hfetch | ⟨e, hfetch⟩ | ⟨b, hfetch⟩ | hfetch | hfetch | hfetch | hfetch |
        hfetch | hfetch | hfetch | hfetch | hfetch
      · simp only [coreMicroLabel, coreSubsetDispatcher, hfetch]
        rw [hnext]
        simp only [harity, ↓reduceIte]
        rw [stepAux_liftCoreStmtRoute]
        change some (embedCoreRouteCfg P pc
          (TM2.stepAux ((compile (coreMicroProg P pc)).m label) var stk)) = some (match
          TM2.stepAux ((compile (coreMicroProg P pc)).m label) var stk with
          | ⟨some nextLabel, outVar, outStk⟩ =>
              embedCoreRouteCfg P pc ⟨some nextLabel, outVar, outStk⟩
          | ⟨none, outVar, outStk⟩ =>
              match coreMicroHaltTarget P pc outVar with
              | some next =>
                  ⟨some (coreDispatchLabel next), coreInitialVar P next, outStk⟩
              | none => ⟨some coreFailLabel, .inr none, outStk⟩)
        generalize haux : TM2.stepAux ((compile (coreMicroProg P pc)).m label) var stk = aux
        rcases aux with ⟨outLabel, outVar, outStk⟩
        cases outLabel with
        | none => rfl
        | some _ => rfl
      all_goals
        simp only [coreMicroLabel, coreSubsetDispatcher, hfetch]
        rw [stepAux_liftCoreStmtRoute]
        change some (embedCoreRouteCfg P pc
          (TM2.stepAux ((compile (coreMicroProg P pc)).m label) var stk)) = some (match
          TM2.stepAux ((compile (coreMicroProg P pc)).m label) var stk with
          | ⟨some nextLabel, outVar, outStk⟩ =>
              embedCoreRouteCfg P pc ⟨some nextLabel, outVar, outStk⟩
          | ⟨none, outVar, outStk⟩ =>
              match coreMicroHaltTarget P pc outVar with
              | some next =>
                  ⟨some (coreDispatchLabel next), coreInitialVar P next, outStk⟩
              | none => ⟨some coreFailLabel, .inr none, outStk⟩)
        generalize haux : TM2.stepAux ((compile (coreMicroProg P pc)).m label) var stk = aux
        rcases aux with ⟨outLabel, outVar, outStk⟩
        cases outLabel with
        | none => rfl
        | some _ => rfl

theorem coreSubset_routed_cfgRun {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (time : Nat)
    (hsupported : CoreRoutedSupported P pc)
    (cfg out : (compile (coreMicroProg P pc)).Cfg)
    (run : cfgRun (coreMicroProg P pc) cfg time = some out) :
    cfgRun (coreSubsetDispatcher P) (embedCoreRouteCfg P pc cfg) time =
      some (embedCoreRouteCfg P pc out) := by
  induction time generalizing out with
  | zero =>
      have hout : cfg = out := Option.some.inj run
      subst out
      rfl
  | succ time ih =>
      rw [show time + 1 = time.succ by omega, Nat.succ_eq_add_one,
        cfgRun_succ] at run ⊢
      cases hprefix : cfgRun (coreMicroProg P pc) cfg time with
      | none => simp [hprefix] at run
      | some middle =>
          have hstep : (compile (coreMicroProg P pc)).step middle = some out := by
            simpa [hprefix] using run
          rw [ih middle hprefix]
          exact core_route_step P pc hsupported hstep

def coreMicroCfgCast {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (Q : Prog (vmLayout P))
    (hprog : coreMicroProg P pc = Q) (cfg : (compile Q).Cfg) :
    (compile (coreMicroProg P pc)).Cfg :=
  hprog.symm ▸ cfg

@[simp] theorem coreMicroCfgCast_none {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (Q : Prog (vmLayout P))
    (hprog : coreMicroProg P pc = Q) (var : Q.Var)
    (stk : Stacks (vmLayout P)) :
    coreMicroCfgCast P pc Q hprog ⟨none, var, stk⟩ =
      ⟨none, hprog.symm ▸ var, stk⟩ := by
  subst Q
  rfl

@[simp] theorem coreMicroCfgCast_start {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (Q : Prog (vmLayout P))
    (hprog : coreMicroProg P pc = Q) (stk : Stacks (vmLayout P)) :
    coreMicroCfgCast P pc Q hprog (startCfg Q stk) =
      startCfg (coreMicroProg P pc) stk := by
  subst Q
  rfl

theorem embedCoreRouteCfg_call_halt
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc returnPC : PC P) (fn : F) (arity : Nat)
    (input output : List Bool) (args rest oldEnv : List V)
    (frames : List (Frame P))
    (hfetch : fetch P pc = .call fn arity)
    (hreturn : advance pc 1 = some returnPC)
    (harity : arity = P.arity fn) :
    embedCoreRouteCfg P pc
        (haltCfg (coreMicroProg P pc)
          (vmBoundaryStacks P input output args rest
            (.call returnPC oldEnv :: frames))) =
      coreSubsetCfg P (entryPC P fn) input output args rest
        (.call returnPC oldEnv :: frames) := by
  unfold embedCoreRouteCfg haltCfg coreSubsetCfg
  change (match coreMicroHaltTarget P pc (coreMicroProg P pc).initial with
    | some next =>
        ({ l := some (coreDispatchLabel next), var := coreInitialVar P next, stk :=
          vmBoundaryStacks P input output args rest
            (.call returnPC oldEnv :: frames) } :
          (compile (coreSubsetDispatcher P)).Cfg)
    | none =>
        ({ l := some coreFailLabel, var := .inr none, stk :=
          vmBoundaryStacks P input output args rest
            (.call returnPC oldEnv :: frames) } :
          (compile (coreSubsetDispatcher P)).Cfg)) = _
  rw [coreMicroHaltTarget_call_initial P pc returnPC fn arity hfetch hreturn harity]

theorem embedCoreRouteCfg_cast_halt
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (R : CoreMicroRoute P pc)
    (hroute : coreMicroRoute P pc = R) (var : R.prog.Var)
    (stk : Stacks (vmLayout P)) :
    embedCoreRouteCfg P pc
        (coreMicroCfgCast P pc R.prog (congrArg CoreMicroRoute.prog hroute)
          ⟨none, var, stk⟩) =
      match R.haltTarget var with
      | some next =>
          { l := some (coreDispatchLabel next)
            var := coreInitialVar P next
            stk := stk }
      | none => { l := some coreFailLabel, var := .inr none, stk := stk } := by
  cases hroute
  rfl

theorem embedCoreRouteCfg_ret_success
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc returnPC : PC P)
    (input output : List Bool) (saved values : List V)
    (frames : List (Frame P)) (hfetch : fetch P pc = .ret) :
    embedCoreRouteCfg P pc
        (coreMicroCfgCast P pc (restoreCallFrameProg P)
          (congrArg CoreMicroRoute.prog (coreMicroRoute_ret_eq P pc hfetch))
          (restoreCallSuccessCfg P returnPC
            (vmBoundaryStacks P input output saved values frames))) =
      coreSubsetCfg P returnPC input output saved values frames := by
  let R : CoreMicroRoute P pc :=
    { prog := restoreCallFrameProg P
      haltTarget := restoreCallReturnPC? }
  have hroute : coreMicroRoute P pc = R := coreMicroRoute_ret_eq P pc hfetch
  have hp : congrArg CoreMicroRoute.prog (coreMicroRoute_ret_eq P pc hfetch) =
      congrArg CoreMicroRoute.prog hroute := Subsingleton.elim _ _
  rw [hp]
  unfold restoreCallSuccessCfg
  rw [embedCoreRouteCfg_cast_halt P pc R hroute]
  rfl

theorem coreSubset_routed_cfgRun_as {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (Q : Prog (vmLayout P))
    (hprog : coreMicroProg P pc = Q) (time : Nat)
    (hsupported : CoreRoutedSupported P pc)
    (cfg out : (compile Q).Cfg)
    (run : cfgRun Q cfg time = some out) :
    cfgRun (coreSubsetDispatcher P)
        (embedCoreRouteCfg P pc (coreMicroCfgCast P pc Q hprog cfg)) time =
      some (embedCoreRouteCfg P pc
        (coreMicroCfgCast P pc Q hprog out)) := by
  subst Q
  simpa [coreMicroCfgCast] using
    coreSubset_routed_cfgRun P pc time hsupported cfg out run

theorem coreSubset_ret_routed_run
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc returnPC : PC P) (current saved values : List V)
    (input output : List Bool) (frames : List (Frame P))
    (hfetch : fetch P pc = .ret) :
    cfgRun (coreSubsetDispatcher P)
        (coreSubsetMicroStartCfg P pc
          (vmBoundaryStacks P input output current values
            (.call returnPC saved :: frames)))
        (restoreCallFrameTime current saved) =
      some (coreSubsetCfg P returnPC input output saved values frames) := by
  have hlocal := restoreCallFrame_run P returnPC current saved values
    input output frames
  have hroute := coreMicroRoute_ret_eq P pc hfetch
  have hprog : coreMicroProg P pc = restoreCallFrameProg P := by
    unfold coreMicroProg
    exact congrArg CoreMicroRoute.prog hroute
  have hrouted := coreSubset_routed_cfgRun_as P pc (restoreCallFrameProg P)
    hprog (restoreCallFrameTime current saved) (Or.inr (Or.inl hfetch))
    (startCfg (restoreCallFrameProg P)
      (vmBoundaryStacks P input output current values
        (.call returnPC saved :: frames)))
    (restoreCallSuccessCfg P returnPC
      (vmBoundaryStacks P input output saved values frames)) hlocal
  have hs : embedCoreRouteCfg P pc
        (coreMicroCfgCast P pc (restoreCallFrameProg P) hprog
          (startCfg (restoreCallFrameProg P)
            (vmBoundaryStacks P input output current values
              (.call returnPC saved :: frames)))) =
      coreSubsetMicroStartCfg P pc
        (vmBoundaryStacks P input output current values
          (.call returnPC saved :: frames)) := by
    rw [coreMicroCfgCast_start]
    rfl
  have ho := embedCoreRouteCfg_ret_success P pc returnPC input output
    saved values frames hfetch
  have hsource := congrArg
    (fun cfg => cfgRun (coreSubsetDispatcher P) cfg
      (restoreCallFrameTime current saved)) hs.symm
  have hrun := hrouted
  rw [ho] at hrun
  exact hsource.trans hrun

theorem coreSubset_call_dispatch_step
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc returnPC : PC P) (fn : F) (arity : Nat)
    (input output : List Bool) (env values : List V) (frames : List (Frame P))
    (hfetch : fetch P pc = .call fn arity)
    (hreturn : advance pc 1 = some returnPC)
    (harity : arity = P.arity fn) :
    (compile (coreSubsetDispatcher P)).step
      (coreSubsetCfg P pc input output env values frames) =
    some (coreSubsetMicroStartCfg P pc
      (vmBoundaryStacks P input output env values frames)) := by
  rw [coreSubsetMicroStartCfg_eq]
  simp only [compile_step, Turing.TM2.step, coreSubsetCfg]
  simp only [coreSubsetDispatcher, coreDispatchLabel, hfetch]
  rw [hreturn]
  simp [harity, coreInitialVar,
    coreMicroProg, coreMicroRoute]

theorem coreSubset_ret_dispatch_step
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc returnPC : PC P) (input output : List Bool)
    (env values : List V) (saved : List V) (frames : List (Frame P))
    (hfetch : fetch P pc = .ret) :
    (compile (coreSubsetDispatcher P)).step
      (coreSubsetCfg P pc input output env values
        (.call returnPC saved :: frames)) =
    some (coreSubsetMicroStartCfg P pc
      (vmBoundaryStacks P input output env values
        (.call returnPC saved :: frames))) := by
  have hhead :
      ((vmBoundaryStacks P input output env values
        (.call returnPC saved :: frames)) .frames).head? =
        some (.inl .callTag) := by
    simp [vmBoundaryStacks, vmStacks, encodeFrames, encodeFrame]
    rfl
  rw [coreSubsetMicroStartCfg_eq]
  simp only [compile_step, Turing.TM2.step, coreSubsetCfg]
  simp only [coreSubsetDispatcher, coreDispatchLabel, hfetch]
  simp only [coreRetDispatchStmt, Turing.TM2.stepAux]
  rw [hhead]
  simp [coreFramePresent, coreInitialVar, coreMicroProg]

theorem coreSubset_topRet_exact
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (input output : List Bool)
    (env values : List V) (hfetch : fetch P pc = .ret) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env values []) 2 =
    some (coreSubsetTopRetCfg P pc input output env values) := by
  have hhead :
      ((vmBoundaryStacks P input output env values []) .frames).head? = none := by
    simp [vmBoundaryStacks, vmStacks, encodeFrames]
    rfl
  have hfirst : (compile (coreSubsetDispatcher P)).step
      (coreSubsetCfg P pc input output env values []) =
      some (coreSubsetTopRetLiveCfg P pc input output env values) := by
    simp only [compile_step, Turing.TM2.step, coreSubsetCfg, coreDispatchLabel]
    simp only [coreSubsetDispatcher, hfetch]
    simp only [coreRetDispatchStmt, Turing.TM2.stepAux]
    rw [hhead]
    simp [coreFramePresent, coreSubsetTopRetLiveCfg, coreInitialVar,
      coreTopRetLabel]
    change some (coreSubsetTopRetLiveCfg P pc input output env values) =
      some (coreSubsetTopRetLiveCfg P pc input output env values)
    rfl
  have hsecond : (compile (coreSubsetDispatcher P)).step
      (coreSubsetTopRetLiveCfg P pc input output env values) =
      some (coreSubsetTopRetCfg P pc input output env values) := by
    simp [Turing.TM2.step, coreSubsetDispatcher,
      coreSubsetTopRetLiveCfg, coreSubsetTopRetCfg, coreTopRetLabel]
    change some (coreSubsetTopRetCfg P pc input output env values) =
      some (coreSubsetTopRetCfg P pc input output env values)
    rfl
  have hfirstRun : cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env values []) 1 =
      some (coreSubsetTopRetLiveCfg P pc input output env values) := by
    simpa [cfgRun] using hfirst
  rw [show 2 = 1 + 1 by omega, cfgRun_succ]
  rw [hfirstRun]
  simpa [cfgRun] using hsecond

end RegisterAutomata.PSpace.Lang.Runtime
