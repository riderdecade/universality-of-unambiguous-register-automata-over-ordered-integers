import RegisterAutomata.PSpace.Lang.Runtime.RestoreLetFrame
import RegisterAutomata.PSpace.Machine.StmtSpace

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

inductive RestoreCallPrefixLabel
  | callTag | returnPC | fail
  deriving Fintype, DecidableEq

abbrev RestoreCallPrefixVar {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) := Option (Option (PC P))

abbrev RestoreCallBase {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) := restoreLetFrameProg P

abbrev RestoreCallLabel {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) :=
  RestoreCallPrefixLabel ⊕ (Σ _ : PC P, (RestoreCallBase P).Label)

abbrev RestoreCallVar {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) :=
  RestoreCallPrefixVar P ⊕ (Σ _ : PC P, (RestoreCallBase P).Var)

/-- Extract the dynamically decoded return address only after the verified
restore fiber has been entered.  Prefix and failure states have no target. -/
def restoreCallReturnPC? {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} : RestoreCallVar P → Option (PC P)
  | .inr ⟨pc, _⟩ => some pc
  | _ => none

@[simp] theorem restoreCallReturnPC?_fiber
    {F : Type} [Fintype F] [DecidableEq F] {P : Program F}
    (pc : PC P) (var : (RestoreCallBase P).Var) :
    restoreCallReturnPC? (.inr ⟨pc, var⟩ : RestoreCallVar P) = some pc := rfl

@[simp] theorem restoreCallReturnPC?_prefix
    {F : Type} [Fintype F] [DecidableEq F] {P : Program F}
    (var : RestoreCallPrefixVar P) :
    restoreCallReturnPC? (.inl var : RestoreCallVar P) = none := rfl

instance restoreCallVarInhabited {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Inhabited (RestoreCallVar P) := ⟨.inl none⟩

private def classifyCallTok {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} : Option (FrameTok P) → RestoreCallPrefixVar P
  | some (.inl .callTag) => some none
  | some (.inr (.inl pc)) => some (some pc)
  | _ => none

private def RestoreCallVar.isCallTag {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} : RestoreCallVar P → Bool
  | .inl (some none) => true
  | _ => false

private def RestoreCallVar.isReturnPC {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} : RestoreCallVar P → Bool
  | .inl (some (some _)) => true
  | _ => false

private def RestoreCallVar.returnPC {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} : RestoreCallVar P → PC P
  | .inl (some (some pc)) => pc
  | .inr ⟨pc, _⟩ => pc
  | _ => entryPC P P.main

@[simp] private theorem classify_callTag
    {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} :
    classifyCallTok (some (.inl .callTag : FrameTok P)) = some none := rfl

@[simp] private theorem classify_returnPC
    {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (pc : PC P) :
    classifyCallTok (some (.inr (.inl pc) : FrameTok P)) = some (some pc) := rfl

@[simp] private theorem isCallTag_true
    {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} :
    RestoreCallVar.isCallTag (.inl (some none) : RestoreCallVar P) = true := rfl

@[simp] private theorem isReturnPC_true
    {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (pc : PC P) :
    RestoreCallVar.isReturnPC (.inl (some (some pc)) : RestoreCallVar P) = true := rfl

@[simp] private theorem returnPC_value
    {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (pc : PC P) :
    RestoreCallVar.returnPC (.inl (some (some pc)) : RestoreCallVar P) = pc := rfl

private def restoreProject {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} : RestoreCallVar P → (RestoreCallBase P).Var
  | .inr ⟨_, var⟩ => var
  | _ => (RestoreCallBase P).initial

private def restoreEmbed {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (pc : PC P) :
    (RestoreCallBase P).Var → RestoreCallVar P :=
  fun var => .inr ⟨pc, var⟩

@[simp] private theorem restoreProject_embed
    {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (pc : PC P) (var : (RestoreCallBase P).Var) :
    restoreProject (restoreEmbed pc var) = var := by
  rfl

private def restoreLabelEmbed {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (pc : PC P) :
    (RestoreCallBase P).Label → RestoreCallLabel P :=
  fun label => .inr ⟨pc, label⟩

private def liftRestoreStmt {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (pc : PC P) :
    TM2.Stmt (vmLayout P).Γ (RestoreCallBase P).Label
        (RestoreCallBase P).Var →
      TM2.Stmt (vmLayout P).Γ (RestoreCallLabel P) (RestoreCallVar P)
  | .push key value next =>
      .push key (value ∘ restoreProject) (liftRestoreStmt pc next)
  | .peek key update next =>
      .peek key (fun var head => restoreEmbed pc (update (restoreProject var) head))
        (liftRestoreStmt pc next)
  | .pop key update next =>
      .pop key (fun var head => restoreEmbed pc (update (restoreProject var) head))
        (liftRestoreStmt pc next)
  | .load update next =>
      .load (restoreEmbed pc ∘ update ∘ restoreProject)
        (liftRestoreStmt pc next)
  | .branch test yes no =>
      .branch (test ∘ restoreProject) (liftRestoreStmt pc yes)
        (liftRestoreStmt pc no)
  | .goto next => .goto (restoreLabelEmbed pc ∘ next ∘ restoreProject)
  | .halt => .halt

private def toRestoreVar {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (var : RestoreCallVar P) : RestoreCallVar P :=
  restoreEmbed var.returnPC (RestoreCallBase P).initial

private def toRestoreLabel {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (var : RestoreCallVar P) : RestoreCallLabel P :=
  restoreLabelEmbed var.returnPC (RestoreCallBase P).main

/-- A finite call-return transducer.  Its successful halted local variable
retains the dynamically decoded return PC; this is the input to the future
`ret` dispatcher.  The payload parser is exactly the verified let-frame
parser after the two-token call header is replaced by `letTag`. -/
def restoreCallFrameProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := RestoreCallLabel P
  Var := RestoreCallVar P
  main := .inl .callTag
  initial := .inl none
  code
    | .inl .callTag =>
        .peek .frames (fun _ tok => .inl (classifyCallTok tok))
          (.branch RestoreCallVar.isCallTag
            (.pop .frames (fun var _ => var)
              (.load (fun _ => .inl none) (.goto fun _ => .inl .returnPC)))
            (.goto fun _ => .inl .fail))
    | .inl .returnPC =>
        .peek .frames (fun _ tok => .inl (classifyCallTok tok))
          (.branch RestoreCallVar.isReturnPC
            (.pop .frames (fun var _ => var)
              (.push .frames (fun _ => .inl .letTag)
                (.load toRestoreVar (.goto toRestoreLabel))))
            (.goto fun _ => .inl .fail))
    | .inl .fail => .goto fun _ => .inl .fail
    | .inr ⟨pc, label⟩ =>
        liftRestoreStmt pc ((RestoreCallBase P).code label)

def restoreCallFrameTime (current saved : List V) : Nat :=
  restoreLetFrameTime current saved + 2

private abbrev RestoreCallCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) := (compile (restoreCallFrameProg P)).Cfg

private abbrev RestoreBaseCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) :=
  TM2.Cfg (vmLayout P).Γ (RestoreCallBase P).Label (RestoreCallBase P).Var

/-- The successful halted configuration explicitly exposes the dynamic PC. -/
def restoreCallSuccessCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (stk : Stacks (vmLayout P)) :
    RestoreCallCfg P where
  l := none
  var := restoreEmbed returnPC (RestoreCallBase P).initial
  stk := stk

private def embedRestoreCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) :
    RestoreBaseCfg P → RestoreCallCfg P
  | ⟨label, var, stk⟩ =>
      ⟨label.map (restoreLabelEmbed returnPC), restoreEmbed returnPC var, stk⟩

@[simp] private theorem embedRestoreCfg_stk
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P)
    (cfg : RestoreBaseCfg P) :
    (embedRestoreCfg P returnPC cfg).stk = cfg.stk := by
  cases cfg
  rfl

private theorem stepAux_liftRestoreStmt
    {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (returnPC : PC P)
    (stmt : TM2.Stmt (vmLayout P).Γ (RestoreCallBase P).Label
      (RestoreCallBase P).Var)
    (var : (RestoreCallBase P).Var) (stk : Stacks (vmLayout P)) :
    TM2.stepAux (liftRestoreStmt returnPC stmt) (restoreEmbed returnPC var) stk =
      embedRestoreCfg P returnPC (TM2.stepAux stmt var stk) := by
  induction stmt generalizing var stk with
  | push key value next ih =>
      have hp : restoreProject (restoreEmbed returnPC var) = var := by rfl
      simp only [liftRestoreStmt, Turing.TM2.stepAux, Function.comp_apply, hp]
      exact
        ih var (Function.update stk key (value var :: stk key))
  | peek key update next ih =>
      have hp : restoreProject (restoreEmbed returnPC var) = var := by rfl
      simp only [liftRestoreStmt, Turing.TM2.stepAux, hp]
      exact
        ih (update var (stk key).head?) stk
  | pop key update next ih =>
      have hp : restoreProject (restoreEmbed returnPC var) = var := by rfl
      simp only [liftRestoreStmt, Turing.TM2.stepAux, hp]
      exact
        ih (update var (stk key).head?)
          (Function.update stk key (stk key).tail)
  | load update next ih =>
      have hp : restoreProject (restoreEmbed returnPC var) = var := by rfl
      simp only [liftRestoreStmt, Turing.TM2.stepAux, Function.comp_apply, hp]
      exact ih (update var) stk
  | branch test yes no ihYes ihNo =>
      have hp : restoreProject (restoreEmbed returnPC var) = var := by rfl
      cases htest : test var
      · simp only [liftRestoreStmt, Turing.TM2.stepAux, Function.comp_apply, hp,
          htest]
        exact ihNo var stk
      · simp only [liftRestoreStmt, Turing.TM2.stepAux, Function.comp_apply, hp,
          htest]
        exact ihYes var stk
  | goto next =>
      have hp : restoreProject (restoreEmbed returnPC var) = var := by rfl
      simp [liftRestoreStmt, Turing.TM2.stepAux, Function.comp_apply, hp,
        embedRestoreCfg, restoreLabelEmbed]
      exact rfl
  | halt => rfl

private theorem step_embedRestoreCfg
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P)
    (cfg out : RestoreBaseCfg P)
    (step : (compile (RestoreCallBase P)).step cfg = some out) :
    (compile (restoreCallFrameProg P)).step (embedRestoreCfg P returnPC cfg) =
      some (embedRestoreCfg P returnPC out) := by
  rcases cfg with ⟨label, var, stk⟩
  cases label with
  | none => simp [Turing.TM2.step] at step
  | some label =>
      simp only [compile_step, Turing.TM2.step, restoreCallFrameProg,
        embedRestoreCfg] at step ⊢
      have hout := Option.some.inj step
      subst out
      exact congrArg some (stepAux_liftRestoreStmt returnPC
        ((RestoreCallBase P).code label) var stk)

private theorem cfgRun_embedRestore
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (time : Nat)
    (cfg out : RestoreBaseCfg P)
    (run : cfgRun (RestoreCallBase P) cfg time = some out) :
    cfgRun (restoreCallFrameProg P) (embedRestoreCfg P returnPC cfg) time =
      some (embedRestoreCfg P returnPC out) := by
  induction time generalizing out with
  | zero =>
      have hout : cfg = out := Option.some.inj run
      subst out
      rfl
  | succ time ih =>
      rw [show time + 1 = time.succ by omega, Nat.succ_eq_add_one,
        cfgRun_succ] at run ⊢
      cases hprefix : cfgRun (RestoreCallBase P) cfg time with
      | none => simp [hprefix] at run
      | some middle =>
          have hstep : (compile (RestoreCallBase P)).step middle = some out := by
            simpa [hprefix] using run
          rw [ih middle hprefix]
          exact step_embedRestoreCfg P returnPC middle out hstep

private def callPrefixStacks {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List VTok)
    (frames : List (FrameTok P)) : Stacks (vmLayout P)
  | .input => input
  | .output => output
  | .env => env
  | .values => values
  | .restore | .copy => []
  | .depth => []
  | .frames => frames

@[simp] private theorem callPrefixStacks_frames
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List VTok)
    (frames : List (FrameTok P)) :
    callPrefixStacks P input output env values frames .frames = frames := rfl

private def callPrefixCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (label : RestoreCallLabel P) (var : RestoreCallVar P)
    (input output : List Bool) (env values : List VTok)
    (frames : List (FrameTok P)) : RestoreCallCfg P where
  l := some label
  var := var
  stk := callPrefixStacks P input output env values frames

@[simp] private theorem callPrefixStacks_pop
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List VTok)
    (head : FrameTok P) (tail : List (FrameTok P)) :
    Function.update (callPrefixStacks P input output env values (head :: tail))
      .frames tail = callPrefixStacks P input output env values tail := by
  funext key
  cases key <;> rfl

@[simp] private theorem callPrefixStacks_push
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List VTok)
    (head : FrameTok P) (tail : List (FrameTok P)) :
    Function.update (callPrefixStacks P input output env values tail)
      .frames (head :: tail) =
        callPrefixStacks P input output env values (head :: tail) := by
  funext key
  cases key <;> rfl

private theorem call_frame_tokens
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (saved : List V)
    (tail : List (Frame P)) :
    encodeFrames P (.call returnPC saved :: tail) =
      .inl .callTag :: .inr (.inl returnPC) ::
        (encodeFrame P (.letE saved)).tail ++ encodeFrames P tail := by
  simp [encodeFrames, encodeFrame, List.append_assoc]

private theorem let_frame_tokens_call
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (saved : List V) (tail : List (Frame P)) :
    encodeFrames P (.letE saved :: tail) =
      .inl .letTag :: (encodeFrame P (.letE saved)).tail ++
        encodeFrames P tail := by
  simp [encodeFrames, encodeFrame, List.append_assoc]

private theorem boundary_as_callPrefixStacks
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List V)
    (frames : List (Frame P)) :
    vmBoundaryStacks P input output env values frames =
      callPrefixStacks P input output (encodeValues env) (encodeValues values)
        (encodeFrames P frames) := by
  funext key
  cases key <;> rfl

private theorem step_callTag
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (input output : List Bool)
    (env values : List VTok) (tail : List (FrameTok P)) :
    (compile (restoreCallFrameProg P)).step
      (callPrefixCfg P (.inl .callTag) (.inl none) input output env values
        (.inl .callTag :: .inr (.inl returnPC) :: tail)) =
    some (callPrefixCfg P (.inl .returnPC) (.inl none) input output env values
      (.inr (.inl returnPC) :: tail)) := by
  let expected : RestoreCallCfg P :=
    { l := some (.inl .returnPC)
      var := .inl none
      stk := Function.update
        (callPrefixStacks P input output env values
          (.inl .callTag :: .inr (.inl returnPC) :: tail))
        .frames (.inr (.inl returnPC) :: tail) }
  change some expected = _
  dsimp [expected, callPrefixCfg]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_returnPC
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (input output : List Bool)
    (env values : List VTok) (tail : List (FrameTok P)) :
    (compile (restoreCallFrameProg P)).step
      (callPrefixCfg P (.inl .returnPC) (.inl none) input output env values
        (.inr (.inl returnPC) :: tail)) =
    some (callPrefixCfg P (restoreLabelEmbed returnPC (RestoreCallBase P).main)
      (restoreEmbed returnPC (RestoreCallBase P).initial)
      input output env values (.inl .letTag :: tail)) := by
  let afterPop := Function.update
    (callPrefixStacks P input output env values
      (.inr (.inl returnPC) :: tail)) .frames tail
  let expected : RestoreCallCfg P :=
    { l := some (restoreLabelEmbed returnPC (RestoreCallBase P).main)
      var := restoreEmbed returnPC (RestoreCallBase P).initial
      stk := Function.update afterPop .frames (.inl .letTag :: tail) }
  change some expected = _
  dsimp [expected, callPrefixCfg]
  congr 3
  funext key
  cases key <;> rfl

private theorem restoreCall_prefix_run
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (current saved values : List V)
    (input output : List Bool) (tail : List (Frame P)) :
    machineRun (restoreCallFrameProg P)
      (vmBoundaryStacks P input output current values
        (.call returnPC saved :: tail)) 2 =
    some (embedRestoreCfg P returnPC
      (startCfg (RestoreCallBase P)
        (vmBoundaryStacks P input output current values (.letE saved :: tail)))) := by
  rw [boundary_as_callPrefixStacks, call_frame_tokens,
    boundary_as_callPrefixStacks, let_frame_tokens_call]
  rw [show (2 : Nat) = 1 + 1 by omega, machineRun_succ]
  have hfirst : machineRun (restoreCallFrameProg P)
      (callPrefixStacks P input output (encodeValues current)
        (encodeValues values)
        (.inl .callTag :: .inr (.inl returnPC) ::
          (encodeFrame P (.letE saved)).tail ++ encodeFrames P tail)) 1 =
    some (callPrefixCfg P (.inl .returnPC) (.inl none) input output
      (encodeValues current) (encodeValues values)
      (.inr (.inl returnPC) ::
        (encodeFrame P (.letE saved)).tail ++ encodeFrames P tail)) := by
    rw [machineRun_succ, machineRun_zero]
    exact step_callTag P returnPC input output (encodeValues current)
      (encodeValues values)
      ((encodeFrame P (.letE saved)).tail ++ encodeFrames P tail)
  let middle : (compile (restoreCallFrameProg P)).Cfg :=
    { l := some (.inl .returnPC)
      var := .inl none
      stk := callPrefixStacks P input output (encodeValues current)
        (encodeValues values)
        (.inr (.inl returnPC) ::
          (encodeFrame P (.letE saved)).tail ++ encodeFrames P tail) }
  have hfirst' : machineRun (restoreCallFrameProg P)
      (callPrefixStacks P input output (encodeValues current)
        (encodeValues values)
        (.inl .callTag :: .inr (.inl returnPC) ::
          (encodeFrame P (.letE saved)).tail ++ encodeFrames P tail)) 1 =
      some middle := by
    simpa [middle, callPrefixCfg] using hfirst
  rw [hfirst']
  have hsecond := step_returnPC P returnPC input output (encodeValues current)
    (encodeValues values)
    ((encodeFrame P (.letE saved)).tail ++ encodeFrames P tail)
  have hend : embedRestoreCfg P returnPC
      (startCfg (RestoreCallBase P)
        (callPrefixStacks P input output (encodeValues current)
          (encodeValues values)
          (.inl .letTag :: (encodeFrame P (.letE saved)).tail ++
            encodeFrames P tail))) =
      callPrefixCfg P (restoreLabelEmbed returnPC (RestoreCallBase P).main)
        (restoreEmbed returnPC (RestoreCallBase P).initial) input output
        (encodeValues current) (encodeValues values)
        (.inl .letTag :: (encodeFrame P (.letE saved)).tail ++
          encodeFrames P tail) := by
    rfl
  rw [hend]
  simpa [middle, callPrefixCfg] using hsecond

private theorem cfgRun_add
    {L : Layout} (prog : Prog L) (cfg middle out : (compile prog).Cfg)
    (left right : Nat)
    (hleft : cfgRun prog cfg left = some middle)
    (hright : cfgRun prog middle right = some out) :
    cfgRun prog cfg (left + right) = some out := by
  rw [show left + right = right + left by omega, cfgRun,
    Function.iterate_add_apply]
  change (fun current => current.bind (compile prog).step)^[left] (some cfg) =
    some middle at hleft
  rw [hleft]
  simpa [cfgRun] using hright

theorem restoreCallFrame_run
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (current saved values : List V)
    (input output : List Bool) (tail : List (Frame P)) :
    machineRun (restoreCallFrameProg P)
      (vmBoundaryStacks P input output current values
        (.call returnPC saved :: tail))
      (restoreCallFrameTime current saved) =
    some (restoreCallSuccessCfg P returnPC
      (vmBoundaryStacks P input output saved values tail)) := by
  have hprefix := restoreCall_prefix_run P returnPC current saved values
    input output tail
  have hbase := restoreLetFrame_run P current saved values input output tail
  have hlift := cfgRun_embedRestore P returnPC
    (restoreLetFrameTime current saved)
    (startCfg (RestoreCallBase P)
      (vmBoundaryStacks P input output current values (.letE saved :: tail)))
    (haltCfg (RestoreCallBase P)
      (vmBoundaryStacks P input output saved values tail)) hbase
  have hfull := cfgRun_add (restoreCallFrameProg P)
    (startCfg (restoreCallFrameProg P)
      (vmBoundaryStacks P input output current values
        (.call returnPC saved :: tail)))
    (embedRestoreCfg P returnPC
      (startCfg (RestoreCallBase P)
        (vmBoundaryStacks P input output current values (.letE saved :: tail))))
    (embedRestoreCfg P returnPC
      (haltCfg (RestoreCallBase P)
        (vmBoundaryStacks P input output saved values tail)))
    2 (restoreLetFrameTime current saved) hprefix hlift
  change cfgRun (restoreCallFrameProg P)
    (startCfg (restoreCallFrameProg P)
      (vmBoundaryStacks P input output current values
        (.call returnPC saved :: tail)))
    (restoreCallFrameTime current saved) = _
  rw [show restoreCallFrameTime current saved =
      2 + restoreLetFrameTime current saved by
    unfold restoreCallFrameTime
    omega]
  have hend : embedRestoreCfg P returnPC
      (haltCfg (RestoreCallBase P)
        (vmBoundaryStacks P input output saved values tail)) =
      restoreCallSuccessCfg P returnPC
        (vmBoundaryStacks P input output saved values tail) := by
    rfl
  rw [hend] at hfull
  exact hfull

theorem restoreCallFrame_after_halt
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (current saved values : List V)
    (input output : List Bool) (tail : List (Frame P)) :
    machineRun (restoreCallFrameProg P)
      (vmBoundaryStacks P input output current values
        (.call returnPC saved :: tail))
      (restoreCallFrameTime current saved + 1) = none := by
  rw [machineRun_succ,
    restoreCallFrame_run P returnPC current saved values input output tail]
  rfl

/-- `Exec` fixes the halted local variable to `Prog.initial`, so it cannot
state a dynamic return address.  This is the corresponding exact execution
certificate with the same live-configuration space obligation and the
successful dynamic-PC configuration as endpoint. -/
def RestoreCallExec {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (initial final : Stacks (vmLayout P))
    (returnPC : PC P) (time space : Nat) : Prop :=
  machineRun (restoreCallFrameProg P) initial time =
      some (restoreCallSuccessCfg P returnPC final) ∧
    ∀ elapsed cfg, machineRun (restoreCallFrameProg P) initial elapsed = some cfg →
      total (vmLayout P) cfg.stk ≤ space

theorem restoreCallFrame_exec
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (current saved values : List V)
    (input output : List Bool) (tail : List (Frame P)) :
    RestoreCallExec P
      (vmBoundaryStacks P input output current values
        (.call returnPC saved :: tail))
      (vmBoundaryStacks P input output saved values tail)
      returnPC (restoreCallFrameTime current saved)
      (total (vmLayout P)
          (vmBoundaryStacks P input output current values
            (.call returnPC saved :: tail)) +
        restoreCallFrameTime current saved *
          (restoreCallFrameProg P).pushBound) := by
  constructor
  · exact restoreCallFrame_run P returnPC current saved values input output tail
  · intro elapsed cfg live
    have helapsed : elapsed ≤ restoreCallFrameTime current saved := by
      by_contra hnot
      have hlate : restoreCallFrameTime current saved + 1 ≤ elapsed := by omega
      have hnone := machineRun_none_of_le (restoreCallFrameProg P)
        (vmBoundaryStacks P input output current values
          (.call returnPC saved :: tail))
        (restoreCallFrame_after_halt P returnPC current saved values input output tail)
        hlate
      rw [live] at hnone
      contradiction
    have htotal := machineRun_total_le (restoreCallFrameProg P)
      (vmBoundaryStacks P input output current values
        (.call returnPC saved :: tail)) elapsed cfg live
    exact htotal.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right (restoreCallFrameProg P).pushBound helapsed) _)

end RegisterAutomata.PSpace.Lang.Runtime
