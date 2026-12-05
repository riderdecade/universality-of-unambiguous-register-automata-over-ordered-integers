import RegisterAutomata.PSpace.Lang.Runtime.CoreSubsetRouting
import RegisterAutomata.PSpace.Lang.Runtime.CoreSubsetPrimitiveDispatcher

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

def CoreCfgRunWithin {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (initial final : (compile (coreSubsetDispatcher P)).Cfg)
    (time space : Nat) : Prop :=
  cfgRun (coreSubsetDispatcher P) initial time = some final ∧
    ∀ elapsed, elapsed ≤ time → ∀ cfg,
      cfgRun (coreSubsetDispatcher P) initial elapsed = some cfg →
        total (vmLayout P) cfg.stk ≤ space

theorem coreCfgRunWithin_of_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (initial final : (compile (coreSubsetDispatcher P)).Cfg)
    (time : Nat)
    (run : cfgRun (coreSubsetDispatcher P) initial time = some final) :
    CoreCfgRunWithin P initial final time
      (total (vmLayout P) initial.stk +
        time * (coreSubsetDispatcher P).pushBound) := by
  constructor
  · exact run
  · intro elapsed helapsed cfg hlive
    have htotal := cfgRun_total_le (coreSubsetDispatcher P) initial elapsed cfg hlive
    exact htotal.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right (coreSubsetDispatcher P).pushBound helapsed) _)

theorem coreSubset_call_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc returnPC : PC P) (fn : F) (arity : Nat)
    (args : List V) (hlength : args.length = arity) (rest oldEnv : List V)
    (input output : List Bool) (frames : List (Frame P))
    (hfetch : fetch P pc = .call fn arity)
    (hreturn : advance pc 1 = some returnPC)
    (harity : arity = P.arity fn) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output oldEnv (args.reverse ++ rest) frames)
      (callEntryTime oldEnv args + 1) =
    some (coreSubsetCfg P (entryPC P fn) input output args rest
      (.call returnPC oldEnv :: frames)) := by
  have hprog : coreMicroProg P pc = callEntryProg P returnPC arity := by
    simp [coreMicroProg, coreMicroRoute, hfetch, hreturn, harity]
  have hlocal : machineRun (coreMicroProg P pc)
      (vmBoundaryStacks P input output oldEnv (args.reverse ++ rest) frames)
      (callEntryTime oldEnv args) =
    some (haltCfg (coreMicroProg P pc)
      (vmBoundaryStacks P input output args rest
        (.call returnPC oldEnv :: frames))) := by
    rw [hprog]
    exact callEntry_run P returnPC arity args hlength rest oldEnv input output frames
  have hrouted := coreSubset_routed_cfgRun P pc (callEntryTime oldEnv args)
    (Or.inl ⟨fn, arity, returnPC, hfetch, hreturn, harity⟩)
    (startCfg (coreMicroProg P pc)
      (vmBoundaryStacks P input output oldEnv (args.reverse ++ rest) frames))
    (haltCfg (coreMicroProg P pc)
      (vmBoundaryStacks P input output args rest
        (.call returnPC oldEnv :: frames))) hlocal
  rw [core_cfgRun_succ_front]
  have hdispatch :
      (compile (coreSubsetDispatcher P)).step
        (coreSubsetCfg P pc input output oldEnv (args.reverse ++ rest) frames) =
      some (coreSubsetMicroStartCfg P pc
        (vmBoundaryStacks P input output oldEnv (args.reverse ++ rest) frames)) := by
    exact coreSubset_call_dispatch_step P pc returnPC fn arity input output
      oldEnv (args.reverse ++ rest) frames hfetch hreturn harity
  simp only [hdispatch]
  rw [coreSubsetMicroStartCfg_eq]
  have hout : embedCoreRouteCfg P pc
      (haltCfg (coreMicroProg P pc)
        (vmBoundaryStacks P input output args rest
          (.call returnPC oldEnv :: frames))) =
      coreSubsetCfg P (entryPC P fn) input output args rest
        (.call returnPC oldEnv :: frames) := by
    exact embedCoreRouteCfg_call_halt P pc returnPC fn arity input output
      args rest oldEnv frames hfetch hreturn harity
  rw [← hout]
  exact hrouted

theorem coreSubset_ret_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc returnPC : PC P) (current saved values : List V)
    (input output : List Bool) (frames : List (Frame P))
    (hfetch : fetch P pc = .ret) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output current values
        (.call returnPC saved :: frames))
      (restoreCallFrameTime current saved + 1) =
    some (coreSubsetCfg P returnPC input output saved values frames) := by
  rw [core_cfgRun_succ_front]
  have hdispatch :
      (compile (coreSubsetDispatcher P)).step
        (coreSubsetCfg P pc input output current values
          (.call returnPC saved :: frames)) =
      some (coreSubsetMicroStartCfg P pc
        (vmBoundaryStacks P input output current values
          (.call returnPC saved :: frames))) := by
    exact coreSubset_ret_dispatch_step P pc returnPC input output current values
      saved frames hfetch
  rw [hdispatch]
  change cfgRun (coreSubsetDispatcher P)
      (coreSubsetMicroStartCfg P pc
        (vmBoundaryStacks P input output current values
          (.call returnPC saved :: frames)))
      (restoreCallFrameTime current saved) =
    some (coreSubsetCfg P returnPC input output saved values frames)
  exact coreSubset_ret_routed_run P pc returnPC current saved values input
    output frames hfetch

theorem coreSubset_topRet_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (input output : List Bool)
    (env values : List V) (hfetch : fetch P pc = .ret) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env values []) 2 =
    some (coreSubsetTopRetCfg P pc input output env values) := by
  exact coreSubset_topRet_exact P pc input output env values hfetch

theorem coreSubset_call_load0_ret_run
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (callPc returnPC calleeLoad calleeRet : PC P)
    (fn : F) (arg : V) (rest oldEnv : List V)
    (frames : List (Frame P))
    (hcall : fetch P callPc = .call fn 1)
    (hreturn : advance callPc 1 = some returnPC)
    (harity : P.arity fn = 1)
    (hentry : entryPC P fn = calleeLoad)
    (hload : fetch P calleeLoad = .load 0)
    (hloadNext : advance calleeLoad 1 = some calleeRet)
    (hret : fetch P calleeRet = .ret) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P callPc [] [] oldEnv (arg :: rest) frames)
      ((callEntryTime oldEnv [arg] + 1) +
        (3 * (encodeV arg).length + 3) +
        (restoreCallFrameTime [arg] oldEnv + 1)) =
    some (coreSubsetCfg P returnPC [] [] oldEnv (arg :: rest) frames) := by
  have hc := coreSubset_call_run P callPc returnPC fn 1 [arg] rfl rest oldEnv
    [] [] frames hcall hreturn harity.symm
  have hl := coreSubset_load_run P calleeLoad calleeRet 0 [] arg [] rest
    (.call returnPC oldEnv :: frames) hload rfl hloadNext
  have hr := coreSubset_ret_run P calleeRet returnPC [arg] oldEnv (arg :: rest)
    [] [] frames hret
  have hc' : cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P callPc [] [] oldEnv (arg :: rest) frames)
      (callEntryTime oldEnv [arg] + 1) =
    some (coreSubsetCfg P calleeLoad [] [] [arg] rest
      (.call returnPC oldEnv :: frames)) := by
    simpa [hentry] using hc
  rw [show (callEntryTime oldEnv [arg] + 1) +
      (3 * (encodeV arg).length + 3) +
      (restoreCallFrameTime [arg] oldEnv + 1) =
      (callEntryTime oldEnv [arg] + 1) +
        ((3 * (encodeV arg).length + 3) +
          (restoreCallFrameTime [arg] oldEnv + 1)) by omega,
    core_cfgRun_add, hc']
  simp only [Option.bind_some]
  rw [core_cfgRun_add]
  have hl' : cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P calleeLoad [] [] [arg] rest
        (.call returnPC oldEnv :: frames))
      (3 * (encodeV arg).length + 3) =
    some (coreSubsetCfg P calleeRet [] [] [arg] (arg :: rest)
      (.call returnPC oldEnv :: frames)) := by
    simpa [encodedValuesSize] using hl
  rw [hl']
  simpa using hr

end RegisterAutomata.PSpace.Lang.Runtime
