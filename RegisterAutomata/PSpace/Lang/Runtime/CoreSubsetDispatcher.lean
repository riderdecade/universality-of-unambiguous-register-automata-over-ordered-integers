import RegisterAutomata.PSpace.Lang.Runtime.CoreMicroRoute

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

abbrev CoreMicroLabel {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) := Σ pc : PC P, (coreMicroProg P pc).Label

abbrev CoreMicroVar {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) := Σ pc : PC P, (coreMicroProg P pc).Var

abbrev CoreVar {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) := CoreMicroVar P ⊕ Option VTok

abbrev CoreSubsetLabel {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) := PC P ⊕ (CoreMicroLabel P ⊕ Bool)

def coreDispatchLabel {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (pc : PC P) : CoreSubsetLabel P := .inl pc

def coreMicroLabel {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (label : CoreMicroLabel P) : CoreSubsetLabel P :=
  .inr (.inl label)

def coreFailLabel {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} : CoreSubsetLabel P := .inr (.inr false)

def coreTopRetLabel {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} : CoreSubsetLabel P := .inr (.inr true)

def coreInitialVar {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) : CoreVar P :=
  .inl ⟨pc, (coreMicroProg P pc).initial⟩

private instance coreVarInhabited {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Inhabited (CoreVar P) :=
  ⟨coreInitialVar P (entryPC P P.main)⟩

private def coreVarAt {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (var : CoreVar P) :
    (coreMicroProg P pc).Var :=
  match var with
  | .inl micro =>
      if h : micro.1 = pc then h ▸ micro.2 else (coreMicroProg P pc).initial
  | .inr _ => (coreMicroProg P pc).initial

@[simp] theorem coreVarAt_self {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (pc : PC P)
    (var : (coreMicroProg P pc).Var) :
    coreVarAt P pc (.inl ⟨pc, var⟩) = var := by
  simp [coreVarAt]

def coreBranchProject {F : Type} [Fintype F] [DecidableEq F]
    (_P : Program F) (_pc : PC _P) : CoreVar _P → Option VTok
  | .inr var => var
  | .inl _ => none

def coreBranchEmbed {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (_pc : PC P) (var : Option VTok) : CoreVar P :=
  .inr var

def coreTokenIs : VTok → Option VTok → Bool
  | .natOpen, some .natOpen => true
  | .listOpen, some .listOpen => true
  | .bit false, some (.bit false) => true
  | .bit true, some (.bit true) => true
  | .close, some .close => true
  | _, _ => false

def coreBranchFailStmt {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) :
    TM2.Stmt (vmLayout P).Γ (CoreSubsetLabel P) (CoreVar P) :=
  .load (fun _ => coreInitialVar P pc) (.goto fun _ => coreFailLabel)

def coreBranchGoto {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (target : Option (PC P)) :
    TM2.Stmt (vmLayout P).Γ (CoreSubsetLabel P) (CoreVar P) :=
  match target with
  | some next =>
      .load (fun _ => coreInitialVar P next) (.goto fun _ => coreDispatchLabel next)
  | none => coreBranchFailStmt P pc

def coreExpectAndPop {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (expected : VTok)
    (next : TM2.Stmt (vmLayout P).Γ (CoreSubsetLabel P) (CoreVar P)) :
    TM2.Stmt (vmLayout P).Γ (CoreSubsetLabel P) (CoreVar P) :=
  .peek .values (fun _ head => coreBranchEmbed P pc head)
    (.branch (fun var => coreTokenIs expected
        (coreBranchProject P pc var))
      (.pop .values (fun _ _ => coreBranchEmbed P pc none) next)
      (coreBranchFailStmt P pc))

def coreChooseBranch {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P)
    (falseTarget trueTarget : Option (PC P)) :
    TM2.Stmt (vmLayout P).Γ (CoreSubsetLabel P) (CoreVar P) :=
  .peek .values (fun _ head => coreBranchEmbed P pc head)
    (.branch (fun var => coreTokenIs (.bit true)
        (coreBranchProject P pc var))
      (.pop .values (fun _ _ => coreBranchEmbed P pc none)
        (coreExpectAndPop P pc .close
          (coreBranchGoto P pc trueTarget)))
      (.branch (fun var => coreTokenIs (.bit false)
          (coreBranchProject P pc var))
        (.pop .values (fun _ _ => coreBranchEmbed P pc none)
          (coreExpectAndPop P pc .close
            (coreBranchGoto P pc falseTarget)))
        (coreBranchFailStmt P pc)))

def coreBranchStmt {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P)
    (falseTarget trueTarget : Option (PC P)) :
    TM2.Stmt (vmLayout P).Γ (CoreSubsetLabel P) (CoreVar P) :=
  coreExpectAndPop P pc .natOpen
    (coreExpectAndPop P pc (.bit true)
      (coreExpectAndPop P pc (.bit false)
        (coreChooseBranch P pc falseTarget trueTarget)))

def coreSelectedBranchStmt {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) :
    TM2.Stmt (vmLayout P).Γ (CoreSubsetLabel P) (CoreVar P) :=
  match fetch P pc with
  | .branch falseOffset =>
      coreBranchStmt P pc
        (advance pc falseOffset) (advance pc 1)
  | _ => coreBranchFailStmt P pc

private def liftCoreStmt {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (exit : Option (PC P)) :
    TM2.Stmt (vmLayout P).Γ (coreMicroProg P pc).Label
        (coreMicroProg P pc).Var →
      TM2.Stmt (vmLayout P).Γ (CoreSubsetLabel P) (CoreVar P)
  | .push key value next =>
      .push key (fun var => value (coreVarAt P pc var))
        (liftCoreStmt P pc exit next)
  | .peek key update next =>
      .peek key (fun var tok => .inl ⟨pc, update (coreVarAt P pc var) tok⟩)
        (liftCoreStmt P pc exit next)
  | .pop key update next =>
      .pop key (fun var tok => .inl ⟨pc, update (coreVarAt P pc var) tok⟩)
        (liftCoreStmt P pc exit next)
  | .load update next =>
      .load (fun var => .inl ⟨pc, update (coreVarAt P pc var)⟩)
        (liftCoreStmt P pc exit next)
  | .branch test yes no =>
      .branch (fun var => test (coreVarAt P pc var))
        (liftCoreStmt P pc exit yes) (liftCoreStmt P pc exit no)
  | .goto next =>
      .goto fun var => coreMicroLabel ⟨pc, next (coreVarAt P pc var)⟩
  | .halt =>
      match exit with
      | some next =>
          .load (fun _ => coreInitialVar P next)
            (.goto fun _ => coreDispatchLabel next)
      | none => .goto fun _ => coreFailLabel

def coreRouteVar {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P)
    (target : (coreMicroProg P pc).Var → Option (PC P))
    (var : CoreVar P) : CoreVar P :=
  match target (coreVarAt P pc var) with
  | some next => coreInitialVar P next
  | none => .inr none

def coreRouteLabel {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} : CoreVar P → CoreSubsetLabel P
  | .inl micro => coreDispatchLabel micro.1
  | .inr _ => coreFailLabel

/-- Lift a micro-program whose halt target depends on its final finite local
state.  The target is read before the global variable is reset. -/
def liftCoreStmtRoute {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P)
    (target : (coreMicroProg P pc).Var → Option (PC P)) :
    TM2.Stmt (vmLayout P).Γ (coreMicroProg P pc).Label
        (coreMicroProg P pc).Var →
      TM2.Stmt (vmLayout P).Γ (CoreSubsetLabel P) (CoreVar P)
  | .push key value next =>
      .push key (fun var => value (coreVarAt P pc var))
        (liftCoreStmtRoute P pc target next)
  | .peek key update next =>
      .peek key (fun var tok => .inl ⟨pc, update (coreVarAt P pc var) tok⟩)
        (liftCoreStmtRoute P pc target next)
  | .pop key update next =>
      .pop key (fun var tok => .inl ⟨pc, update (coreVarAt P pc var) tok⟩)
        (liftCoreStmtRoute P pc target next)
  | .load update next =>
      .load (fun var => .inl ⟨pc, update (coreVarAt P pc var)⟩)
        (liftCoreStmtRoute P pc target next)
  | .branch test yes no =>
      .branch (fun var => test (coreVarAt P pc var))
        (liftCoreStmtRoute P pc target yes)
        (liftCoreStmtRoute P pc target no)
  | .goto next =>
      .goto fun var => coreMicroLabel ⟨pc, next (coreVarAt P pc var)⟩
  | .halt =>
      .load (coreRouteVar P pc target) (.goto coreRouteLabel)

def coreFramePresent {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} : CoreVar P → Bool
  | .inr (some _) => true
  | _ => false

def coreRetDispatchStmt {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) :
    TM2.Stmt (vmLayout P).Γ (CoreSubsetLabel P) (CoreVar P) :=
  .peek .frames (fun _ head => .inr (head.map fun _ => .close))
    (.branch coreFramePresent
      (.load (fun _ => coreInitialVar P pc)
        (.goto fun _ => coreMicroLabel ⟨pc, (coreMicroProg P pc).main⟩))
      (.load (fun _ => coreInitialVar P pc) (.goto fun _ => coreTopRetLabel)))

/-- One finite program, not a sum of executions: its dispatch boundary selects
the supported data/let/call/return microcode, performs a jump, or validates
and removes a branch boolean. Other apply operations fail; folds are routed by the branch tag of their microcode. -/
def coreSubsetDispatcher {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := CoreSubsetLabel P
  Var := CoreVar P
  main := coreDispatchLabel (entryPC P P.main)
  initial := coreInitialVar P (entryPC P P.main)
  code
    | .inl pc =>
        match fetch P pc with
        | .pushLit _ | .load _ | .apply .nil 0 | .apply .isNil 1 |
            .enterLet | .exitLet =>
            .load (fun _ => coreInitialVar P pc)
              (.goto fun _ => coreMicroLabel ⟨pc, (coreMicroProg P pc).main⟩)
        | .jump offset =>
            match advance pc offset with
            | some next =>
                .load (fun _ => coreInitialVar P next)
                  (.goto fun _ => coreDispatchLabel next)
            | none => .goto fun _ => coreFailLabel
        | .branch _ => coreSelectedBranchStmt P pc
        | .call fn arity =>
            match advance pc 1 with
            | some _ =>
                if arity = P.arity fn then
                  .load (fun _ => coreInitialVar P pc)
                    (.goto fun _ => coreMicroLabel ⟨pc, (coreMicroProg P pc).main⟩)
                else .goto fun _ => coreFailLabel
            | none => .goto fun _ => coreFailLabel
        | .ret => coreRetDispatchStmt P pc
        | .foldInit _ | .foldNext _ | .apply .tail 1 | .apply .head 1 |
            .apply .cons 2 | .apply .add 2 | .apply .sub 2 | .apply .eq 2 |
            .apply .succ 1 | .apply .pred 1 | .apply .isZero 1 =>
            .load (fun _ => coreInitialVar P pc)
              (.goto fun _ => coreMicroLabel ⟨pc, (coreMicroProg P pc).main⟩)
        | _ => .goto fun _ => coreFailLabel
    | .inr (.inl ⟨pc, label⟩) =>
        match fetch P pc with
        | .pushLit _ | .load _ | .apply .nil 0 | .apply .isNil 1 |
            .enterLet | .exitLet =>
            liftCoreStmt P pc (advance pc 1) ((coreMicroProg P pc).code label)
        | .call fn arity =>
            match advance pc 1 with
            | some _ =>
                if arity = P.arity fn then
                  liftCoreStmtRoute P pc (coreMicroHaltTarget P pc)
                    ((coreMicroProg P pc).code label)
                else .goto fun _ => coreFailLabel
            | none => .goto fun _ => coreFailLabel
        | .ret =>
            liftCoreStmtRoute P pc (coreMicroHaltTarget P pc)
              ((coreMicroProg P pc).code label)
        | .foldInit _ | .foldNext _ | .apply .tail 1 | .apply .head 1 |
            .apply .cons 2 | .apply .add 2 | .apply .sub 2 | .apply .eq 2 |
            .apply .succ 1 | .apply .pred 1 | .apply .isZero 1 =>
            liftCoreStmtRoute P pc (coreMicroHaltTarget P pc)
              ((coreMicroProg P pc).code label)
        | _ => .goto fun _ => coreFailLabel
    | .inr (.inr false) => .goto fun _ => coreFailLabel
    | .inr (.inr true) => .halt

def coreSubsetCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (current : PC P) (input output : List Bool)
    (env values : List V) (frames : List (Frame P)) :
    (compile (coreSubsetDispatcher P)).Cfg where
  l := some (coreDispatchLabel current)
  var := coreInitialVar P current
  stk := vmBoundaryStacks P input output env values frames

def coreSubsetFailCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (current : PC P) (input output : List Bool)
    (env values : List V) (frames : List (Frame P)) :
    (compile (coreSubsetDispatcher P)).Cfg where
  l := some coreFailLabel
  var := coreInitialVar P current
  stk := vmBoundaryStacks P input output env values frames

def coreSubsetTopRetCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (current : PC P) (input output : List Bool)
    (env values : List V) :
    (compile (coreSubsetDispatcher P)).Cfg where
  l := none
  var := coreInitialVar P current
  stk := vmBoundaryStacks P input output env values []

def coreSubsetTopRetLiveCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (current : PC P) (input output : List Bool)
    (env values : List V) :
    (compile (coreSubsetDispatcher P)).Cfg where
  l := some coreTopRetLabel
  var := coreInitialVar P current
  stk := vmBoundaryStacks P input output env values []

def embedCoreCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) :
    (compile (coreMicroProg P pc)).Cfg →
      (compile (coreSubsetDispatcher P)).Cfg
  | ⟨some label, var, stk⟩ =>
      ⟨some (coreMicroLabel ⟨pc, label⟩), .inl ⟨pc, var⟩, stk⟩
  | ⟨none, _, stk⟩ => ⟨some (coreDispatchLabel next), coreInitialVar P next, stk⟩

private theorem stepAux_liftCoreStmt {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (pc next : PC P)
    (stmt : TM2.Stmt (vmLayout P).Γ (coreMicroProg P pc).Label
      (coreMicroProg P pc).Var)
    (var : (coreMicroProg P pc).Var) (stk : Stacks (vmLayout P)) :
    TM2.stepAux (liftCoreStmt P pc (some next) stmt) (.inl ⟨pc, var⟩) stk =
      embedCoreCfg P pc next (TM2.stepAux stmt var stk) := by
  induction stmt generalizing var stk with
  | push key value rest ih =>
      simp only [liftCoreStmt, Turing.TM2.stepAux, coreVarAt_self]
      convert ih var (Function.update stk key (value var :: stk key)) using 1
      congr
  | peek key update rest ih =>
      simp only [liftCoreStmt, Turing.TM2.stepAux, coreVarAt_self]
      convert ih (update var (stk key).head?) stk using 1
      congr
  | pop key update rest ih =>
      simp only [liftCoreStmt, Turing.TM2.stepAux, coreVarAt_self]
      convert ih (update var (stk key).head?)
        (Function.update stk key (stk key).tail) using 1
      congr
  | load update rest ih =>
      simpa [liftCoreStmt, Turing.TM2.stepAux] using ih (update var) stk
  | branch test yes no ihYes ihNo =>
      cases htest : test var <;>
        simp [liftCoreStmt, Turing.TM2.stepAux, htest, ihYes, ihNo]
  | goto rest => simp [liftCoreStmt, Turing.TM2.stepAux, embedCoreCfg]; rfl
  | halt => simp [liftCoreStmt, Turing.TM2.stepAux, embedCoreCfg]; rfl

private theorem core_micro_step {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P)
    (hsupported : CoreMicroSupported P pc)
    (hnext : advance pc 1 = some next)
    {cfg out : (compile (coreMicroProg P pc)).Cfg}
    (hstep : (compile (coreMicroProg P pc)).step cfg = some out) :
    (compile (coreSubsetDispatcher P)).step (embedCoreCfg P pc next cfg) =
      some (embedCoreCfg P pc next out) := by
  rcases cfg with ⟨label, var, stk⟩
  cases label with
  | none => simp [Turing.TM2.step] at hstep
  | some label =>
      simp only [compile_step, Turing.TM2.step, embedCoreCfg]
      have hout := Option.some.inj hstep
      subst out
      rcases hsupported with ⟨value, hfetch⟩ | ⟨index, hfetch⟩ | hfetch |
        hfetch | hfetch | hfetch
      · simp only [coreMicroLabel, coreSubsetDispatcher, hfetch, hnext]
        rw [stepAux_liftCoreStmt]
        rfl
      · simp only [coreMicroLabel, coreSubsetDispatcher, hfetch, hnext]
        rw [stepAux_liftCoreStmt]
        rfl
      · simp only [coreMicroLabel, coreSubsetDispatcher, hfetch, hnext]
        rw [stepAux_liftCoreStmt]
        rfl
      · simp only [coreMicroLabel, coreSubsetDispatcher, hfetch, hnext]
        rw [stepAux_liftCoreStmt]
        rfl
      · simp only [coreMicroLabel, coreSubsetDispatcher, hfetch, hnext]
        rw [stepAux_liftCoreStmt]
        rfl
      · simp only [coreMicroLabel, coreSubsetDispatcher, hfetch, hnext]
        rw [stepAux_liftCoreStmt]
        rfl

theorem core_micro_cfgRun {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P)
    (hsupported : CoreMicroSupported P pc)
    (hnext : advance pc 1 = some next) (time : Nat)
    (cfg out : (compile (coreMicroProg P pc)).Cfg)
    (run : cfgRun (coreMicroProg P pc) cfg time = some out) :
    cfgRun (coreSubsetDispatcher P) (embedCoreCfg P pc next cfg) time =
      some (embedCoreCfg P pc next out) := by
  induction time generalizing out with
  | zero =>
      have hout : cfg = out := Option.some.inj run
      subst out
      rfl
  | succ time ih =>
      rw [show time + 1 = time.succ by omega, Nat.succ_eq_add_one, cfgRun_succ] at run ⊢
      cases hprefix : cfgRun (coreMicroProg P pc) cfg time with
      | none => simp [hprefix] at run
      | some middle =>
          have hstep : (compile (coreMicroProg P pc)).step middle = some out := by
            simpa [hprefix] using run
          rw [ih middle hprefix]
          exact core_micro_step P pc next hsupported hnext hstep

theorem core_iterate_none {L : Layout} (Q : Prog L) (time : Nat) :
    (fun current => current.bind (compile Q).step)^[time] none = none := by
  induction time with
  | zero => rfl
  | succ time ih => rw [Function.iterate_succ_apply]; exact ih

theorem core_cfgRun_succ_front {L : Layout} (Q : Prog L)
    (cfg : (compile Q).Cfg) (time : Nat) :
    cfgRun Q cfg (time + 1) =
      ((compile Q).step cfg).bind fun next => cfgRun Q next time := by
  rw [cfgRun, show time + 1 = time.succ by omega, Function.iterate_succ_apply]
  cases hstep : (compile Q).step cfg with
  | some next => simp only [Option.bind_some, hstep]; rfl
  | none =>
      simp only [Option.bind_some, hstep, Option.bind_none]
      exact core_iterate_none Q time

theorem core_dispatch_step {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P)
    (hsupported : CoreMicroSupported P pc)
    (input output : List Bool) (env values : List V) (frames : List (Frame P)) :
    (compile (coreSubsetDispatcher P)).step
        (coreSubsetCfg P pc input output env values frames) =
      some (embedCoreCfg P pc next
        (startCfg (coreMicroProg P pc)
          (vmBoundaryStacks P input output env values frames))) := by
  simp only [compile_step, Turing.TM2.step, coreSubsetCfg]
  rcases hsupported with ⟨value, hfetch⟩ | ⟨index, hfetch⟩ | hfetch |
    hfetch | hfetch | hfetch
  · simp [coreSubsetDispatcher, coreDispatchLabel, hfetch, coreInitialVar]; rfl
  · simp [coreSubsetDispatcher, coreDispatchLabel, hfetch, coreInitialVar]; rfl
  · simp [coreSubsetDispatcher, coreDispatchLabel, hfetch, coreInitialVar]; rfl
  · simp [coreSubsetDispatcher, coreDispatchLabel, hfetch, coreInitialVar]; rfl
  · simp [coreSubsetDispatcher, coreDispatchLabel, hfetch, coreInitialVar]; rfl
  · simp [coreSubsetDispatcher, coreDispatchLabel, hfetch, coreInitialVar]; rfl

theorem core_embed_boundary {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List V)
    (frames : List (Frame P)) :
    embedDataStacks P (dataStacks input output env values [] [] 0)
        (encodeFrames P frames) =
      vmBoundaryStacks P input output env values frames := by
  funext key
  cases key <;>
    simp [embedDataStacks, dataStacks, vmBoundaryStacks, vmStacks, encodeValues]
  all_goals rfl

/-- Lift an exact supported micro-program run through the unified dispatch
boundary.  This is the public bridge used by instruction-specific modules;
the dependent fiber representation remains private to this file. -/
theorem coreSubset_micro_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P)
    (hsupported :
      (∃ value, fetch P pc = .pushLit value) ∨
      (∃ index, fetch P pc = .load index) ∨
      fetch P pc = .apply .nil 0 ∨ fetch P pc = .apply .isNil 1 ∨
      fetch P pc = .enterLet ∨ fetch P pc = .exitLet)
    (hnext : advance pc 1 = some next)
    (input output : List Bool) (env values : List V) (frames : List (Frame P))
    (finalEnv finalValues : List V) (finalFrames : List (Frame P))
    (time : Nat)
    (run : machineRun (coreMicroProg P pc)
      (vmBoundaryStacks P input output env values frames) time =
      some (haltCfg (coreMicroProg P pc)
        (vmBoundaryStacks P input output finalEnv finalValues finalFrames))) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env values frames) (time + 1) =
    some (coreSubsetCfg P next input output finalEnv finalValues finalFrames) := by
  have microRun := core_micro_cfgRun P pc next hsupported hnext time
    (startCfg (coreMicroProg P pc)
      (vmBoundaryStacks P input output env values frames))
    (haltCfg (coreMicroProg P pc)
      (vmBoundaryStacks P input output finalEnv finalValues finalFrames)) run
  rw [core_cfgRun_succ_front]
  rw [core_dispatch_step P pc next hsupported input output env values frames]
  simpa [embedCoreCfg, haltCfg, coreSubsetCfg, coreInitialVar] using microRun

end RegisterAutomata.PSpace.Lang.Runtime
