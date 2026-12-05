import RegisterAutomata.PSpace.Machine.Snippet
import RegisterAutomata.PSpace.Lang.Runtime.VMLayoutLift
import RegisterAutomata.PSpace.Lang.Runtime.PushLit

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

/-- The literal writer associated with a program counter.  Its variable type is
always `Unit`; non-literal counters get an unreachable empty writer. -/
def wholePushProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) : Prog (vmLayout P) :=
  liftDataProg P (writeTokensProg DataKey.values
    (match fetch P pc with
    | .pushLit value => encodeV value
    | _ => []))

abbrev WholePushMicroLabel {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) :=
  Σ pc : PC P, (wholePushProg P pc).Label

abbrev PushLitWholeLabel {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) :=
  PC P ⊕ (WholePushMicroLabel P ⊕ Unit)

private def wholeDispatchLabel {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (pc : PC P) : PushLitWholeLabel P :=
  .inl pc

private def wholeMicroLabel {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (micro : WholePushMicroLabel P) : PushLitWholeLabel P :=
  .inr (.inl micro)

private def wholeFailLabel {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} : PushLitWholeLabel P :=
  .inr (.inr ())

/-- A finite-control dispatcher containing a literal micro-program for every PC
of the fixed source program `P`. -/
def pushLitWholeDispatcher {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := PushLitWholeLabel P
  Var := Unit
  main := wholeDispatchLabel (entryPC P P.main)
  initial := ()
  code
    | .inl pc =>
        match fetch P pc with
        | .pushLit _ => .goto fun _ =>
            wholeMicroLabel ⟨pc, (wholePushProg P pc).main⟩
        | _ => .goto fun _ => wholeFailLabel
    | .inr (.inl ⟨pc, label⟩) =>
        match fetch P pc with
        | .pushLit _ =>
            match advance pc 1 with
            | some next => redirectHalt
                (fun inner => wholeMicroLabel ⟨pc, inner⟩)
                (wholeDispatchLabel next) ((wholePushProg P pc).code label)
            | none => redirectHalt
                (fun inner => wholeMicroLabel ⟨pc, inner⟩)
                wholeFailLabel ((wholePushProg P pc).code label)
        | _ => .goto fun _ => wholeFailLabel
    | .inr (.inr _) => .goto fun _ => wholeFailLabel

def pushLitWholeCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (current : PC P) (input output : List Bool)
    (env values : List V) (frames : List (Frame P)) :
    (compile (pushLitWholeDispatcher P)).Cfg where
  l := some (wholeDispatchLabel current)
  var := ()
  stk := vmBoundaryStacks P input output env values frames

private def embedWholeCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) :
    (compile (wholePushProg P pc)).Cfg →
      (compile (pushLitWholeDispatcher P)).Cfg
  | ⟨some label, var, stk⟩ =>
      ⟨some (wholeMicroLabel ⟨pc, label⟩), var, stk⟩
  | ⟨none, var, stk⟩ =>
      ⟨some (wholeDispatchLabel next), var, stk⟩

private theorem stepAux_redirectWhole {L : Layout}
    {OldLabel NewLabel Var : Type} (embed : OldLabel → NewLabel) (exit : NewLabel)
    (stmt : TM2.Stmt L.Γ OldLabel Var) (var : Var) (stk : Stacks L) :
    TM2.stepAux (redirectHalt embed exit stmt) var stk =
      match TM2.stepAux stmt var stk with
      | ⟨some label, nextVar, nextStk⟩ => ⟨some (embed label), nextVar, nextStk⟩
      | ⟨none, nextVar, nextStk⟩ => ⟨some exit, nextVar, nextStk⟩ := by
  induction stmt generalizing var stk with
  | push key value next ih =>
      simpa [redirectHalt, Turing.TM2.stepAux] using
        ih var (Function.update stk key (value var :: stk key))
  | peek key update next ih =>
      simpa [redirectHalt, Turing.TM2.stepAux] using ih (update var (stk key).head?) stk
  | pop key update next ih =>
      simpa [redirectHalt, Turing.TM2.stepAux] using
        ih (update var (stk key).head?) (Function.update stk key (stk key).tail)
  | load update next ih =>
      simpa [redirectHalt, Turing.TM2.stepAux] using ih (update var) stk
  | branch test yes no ihYes ihNo =>
      cases htest : test var <;>
        simp [redirectHalt, Turing.TM2.stepAux, htest, ihYes, ihNo]
  | goto next => rfl
  | halt => rfl

private theorem whole_micro_step {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (value : V)
    (hfetch : fetch P pc = .pushLit value)
    (hnext : advance pc 1 = some next)
    {cfg out : (compile (wholePushProg P pc)).Cfg}
    (hstep : (compile (wholePushProg P pc)).step cfg = some out) :
    (compile (pushLitWholeDispatcher P)).step (embedWholeCfg P pc next cfg) =
      some (embedWholeCfg P pc next out) := by
  rcases cfg with ⟨label, var, stk⟩
  cases label with
  | none => simp [Turing.TM2.step] at hstep
  | some label =>
      simp only [compile_step, Turing.TM2.step, embedWholeCfg]
      have hout := Option.some.inj hstep
      subst out
      simp only [wholeMicroLabel, pushLitWholeDispatcher, hfetch, hnext]
      change some (TM2.stepAux
        (redirectHalt (fun inner => wholeMicroLabel ⟨pc, inner⟩)
          (wholeDispatchLabel next) ((wholePushProg P pc).code label)) var stk) = _
      change some (TM2.stepAux
        (redirectHalt (fun inner => wholeMicroLabel ⟨pc, inner⟩)
          (wholeDispatchLabel next) ((wholePushProg P pc).code label)) var stk) =
        some (match TM2.stepAux ((wholePushProg P pc).code label) var stk with
          | ⟨some nextLabel, nextVar, nextStk⟩ =>
              ⟨some (wholeMicroLabel ⟨pc, nextLabel⟩), nextVar, nextStk⟩
          | ⟨none, nextVar, nextStk⟩ =>
              ⟨some (wholeDispatchLabel next), nextVar, nextStk⟩)
      rw [stepAux_redirectWhole]
      cases TM2.stepAux ((wholePushProg P pc).code label) var stk with
      | mk nextLabel nextVar nextStk => cases nextLabel <;> rfl

private theorem whole_micro_cfgRun {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (value : V)
    (hfetch : fetch P pc = .pushLit value)
    (hnext : advance pc 1 = some next) (time : Nat)
    (cfg out : (compile (wholePushProg P pc)).Cfg)
    (run : cfgRun (wholePushProg P pc) cfg time = some out) :
    cfgRun (pushLitWholeDispatcher P) (embedWholeCfg P pc next cfg) time =
      some (embedWholeCfg P pc next out) := by
  induction time generalizing out with
  | zero =>
      have hout : cfg = out := Option.some.inj run
      subst out
      rfl
  | succ time ih =>
      rw [show time + 1 = time.succ by omega, Nat.succ_eq_add_one, cfgRun_succ] at run ⊢
      cases hprefix : cfgRun (wholePushProg P pc) cfg time with
      | none => simp [hprefix] at run
      | some middle =>
          have hstep : (compile (wholePushProg P pc)).step middle = some out := by
            simpa [hprefix] using run
          rw [ih middle hprefix]
          exact whole_micro_step P pc next value hfetch hnext hstep

private theorem whole_iterate_none {L : Layout} (Q : Prog L) (time : Nat) :
    (fun current => current.bind (compile Q).step)^[time] none = none := by
  induction time with
  | zero => rfl
  | succ time ih =>
      rw [Function.iterate_succ_apply]
      exact ih

private theorem whole_cfgRun_succ_front {L : Layout} (Q : Prog L)
    (cfg : (compile Q).Cfg) (time : Nat) :
    cfgRun Q cfg (time + 1) =
      ((compile Q).step cfg).bind fun next => cfgRun Q next time := by
  rw [cfgRun, show time + 1 = time.succ by omega, Function.iterate_succ_apply]
  cases hstep : (compile Q).step cfg with
  | some next =>
      simp only [Option.bind_some, hstep]
      rfl
  | none =>
      simp only [Option.bind_some, hstep, Option.bind_none]
      exact whole_iterate_none Q time

private theorem whole_dispatch_step {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (value : V)
    (hfetch : fetch P pc = .pushLit value)
    (input output : List Bool) (env values : List V) (frames : List (Frame P)) :
    (compile (pushLitWholeDispatcher P)).step
        (pushLitWholeCfg P pc input output env values frames) =
      some (embedWholeCfg P pc next
        (startCfg (wholePushProg P pc)
          (vmBoundaryStacks P input output env values frames))) := by
  simp only [compile_step, Turing.TM2.step, pushLitWholeCfg]
  have hcode : (pushLitWholeDispatcher P).code (wholeDispatchLabel pc) =
      TM2.Stmt.goto (fun _ =>
        wholeMicroLabel ⟨pc, (wholePushProg P pc).main⟩) := by
    simp [pushLitWholeDispatcher, wholeDispatchLabel, hfetch]
  rw [hcode]
  rfl

private theorem whole_embed_boundary {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (input output : List Bool)
    (env values : List V) (frames : List (Frame P)) :
    embedDataStacks P (dataStacks input output env values [] [] 0)
        (encodeFrames P frames) =
      vmBoundaryStacks P input output env values frames := by
  funext key
  cases key <;>
    simp [embedDataStacks, dataStacks, vmBoundaryStacks, vmStacks, encodeValues]
  all_goals rfl

theorem pushLitWholeDispatcher_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (value : V)
    (input output : List Bool) (env values : List V) (frames : List (Frame P))
    (hfetch : fetch P pc = .pushLit value)
    (hnext : advance pc 1 = some next) :
    cfgRun (pushLitWholeDispatcher P)
      (pushLitWholeCfg P pc input output env values frames)
      ((encodeV value).length + 2) =
    some (pushLitWholeCfg P next input output env (value :: values) frames) := by
  have dataExec := pushLitProg_exec value input output env values
  have liftedExec := liftDataProg_exec P dataExec (frames := encodeFrames P frames)
  have localRun : machineRun (wholePushProg P pc)
      (vmBoundaryStacks P input output env values frames) ((encodeV value).length + 1) =
      some (haltCfg (wholePushProg P pc)
        (vmBoundaryStacks P input output env (value :: values) frames)) := by
    have hprog : wholePushProg P pc = liftDataProg P (pushLitProg value) := by
      simp [wholePushProg, pushLitProg, hfetch]
    rw [hprog]
    rw [← whole_embed_boundary P input output env values frames,
      ← whole_embed_boundary P input output env (value :: values) frames]
    exact liftedExec.1
  have microRun := whole_micro_cfgRun P pc next value hfetch hnext
    ((encodeV value).length + 1)
    (startCfg (wholePushProg P pc)
      (vmBoundaryStacks P input output env values frames))
    (haltCfg (wholePushProg P pc)
      (vmBoundaryStacks P input output env (value :: values) frames))
    localRun
  rw [show (encodeV value).length + 2 = ((encodeV value).length + 1) + 1 by omega,
    whole_cfgRun_succ_front]
  rw [whole_dispatch_step P pc next value hfetch input output env values frames]
  simpa [embedWholeCfg, haltCfg, pushLitWholeCfg, wholePushProg,
    liftDataProg, writeTokensProg] using microRun

end RegisterAutomata.PSpace.Lang.Runtime
