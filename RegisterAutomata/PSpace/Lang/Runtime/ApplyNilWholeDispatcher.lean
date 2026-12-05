import RegisterAutomata.PSpace.Machine.Snippet
import RegisterAutomata.PSpace.Lang.Runtime.VMLayoutLift
import RegisterAutomata.PSpace.Lang.Runtime.PushLit
import RegisterAutomata.PSpace.Lang.Runtime.VMDataRefinement

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

/-- Static micro-program for one PC.  Only `.apply .nil 0` receives the real
empty-list writer; all other fibers are unreachable empty writers. -/
def applyNilMicroProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) : Prog (vmLayout P) :=
  liftDataProg P (writeTokensProg DataKey.values
    (match fetch P pc with
    | .apply .nil 0 => encodeV (.list [])
    | _ => []))

abbrev ApplyNilMicroLabel {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) := Σ pc : PC P, (applyNilMicroProg P pc).Label

abbrev ApplyNilWholeLabel {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) := PC P ⊕ (ApplyNilMicroLabel P ⊕ Unit)

private def applyNilDispatchLabel {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (pc : PC P) : ApplyNilWholeLabel P := .inl pc

private def applyNilMicroLabel {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (micro : ApplyNilMicroLabel P) : ApplyNilWholeLabel P :=
  .inr (.inl micro)

private def applyNilFailLabel {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} : ApplyNilWholeLabel P := .inr (.inr ())

/-- Fixed-program, all-PC dispatcher for the single instruction
`.apply .nil 0`, implemented only by finite writer microcode. -/
def applyNilWholeDispatcher {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := ApplyNilWholeLabel P
  Var := Unit
  main := applyNilDispatchLabel (entryPC P P.main)
  initial := ()
  code
    | .inl pc =>
        match fetch P pc with
        | .apply .nil 0 => .goto fun _ =>
            applyNilMicroLabel ⟨pc, (applyNilMicroProg P pc).main⟩
        | _ => .goto fun _ => applyNilFailLabel
    | .inr (.inl ⟨pc, label⟩) =>
        match fetch P pc with
        | .apply .nil 0 =>
            match advance pc 1 with
            | some next => redirectHalt
                (fun inner => applyNilMicroLabel ⟨pc, inner⟩)
                (applyNilDispatchLabel next) ((applyNilMicroProg P pc).code label)
            | none => redirectHalt
                (fun inner => applyNilMicroLabel ⟨pc, inner⟩)
                applyNilFailLabel ((applyNilMicroProg P pc).code label)
        | _ => .goto fun _ => applyNilFailLabel
    | .inr (.inr _) => .goto fun _ => applyNilFailLabel

def applyNilWholeCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (current : PC P) (input output : List Bool)
    (env values : List V) (frames : List (Frame P)) :
    (compile (applyNilWholeDispatcher P)).Cfg where
  l := some (applyNilDispatchLabel current)
  var := ()
  stk := vmBoundaryStacks P input output env values frames

private def embedApplyNilCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) :
    (compile (applyNilMicroProg P pc)).Cfg →
      (compile (applyNilWholeDispatcher P)).Cfg
  | ⟨some label, var, stk⟩ =>
      ⟨some (applyNilMicroLabel ⟨pc, label⟩), var, stk⟩
  | ⟨none, var, stk⟩ =>
      ⟨some (applyNilDispatchLabel next), var, stk⟩

private theorem applyNil_stepAux_redirect {L : Layout}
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

private theorem applyNil_micro_step {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P)
    (hfetch : fetch P pc = .apply .nil 0)
    (hnext : advance pc 1 = some next)
    {cfg out : (compile (applyNilMicroProg P pc)).Cfg}
    (hstep : (compile (applyNilMicroProg P pc)).step cfg = some out) :
    (compile (applyNilWholeDispatcher P)).step (embedApplyNilCfg P pc next cfg) =
      some (embedApplyNilCfg P pc next out) := by
  rcases cfg with ⟨label, var, stk⟩
  cases label with
  | none => simp [Turing.TM2.step] at hstep
  | some label =>
      simp only [compile_step, Turing.TM2.step, embedApplyNilCfg]
      have hout := Option.some.inj hstep
      subst out
      simp only [applyNilMicroLabel, applyNilWholeDispatcher, hfetch, hnext]
      change some (TM2.stepAux
        (redirectHalt (fun inner => applyNilMicroLabel ⟨pc, inner⟩)
          (applyNilDispatchLabel next) ((applyNilMicroProg P pc).code label)) var stk) = _
      change some (TM2.stepAux
        (redirectHalt (fun inner => applyNilMicroLabel ⟨pc, inner⟩)
          (applyNilDispatchLabel next) ((applyNilMicroProg P pc).code label)) var stk) =
        some (match TM2.stepAux ((applyNilMicroProg P pc).code label) var stk with
          | ⟨some nextLabel, nextVar, nextStk⟩ =>
              ⟨some (applyNilMicroLabel ⟨pc, nextLabel⟩), nextVar, nextStk⟩
          | ⟨none, nextVar, nextStk⟩ =>
              ⟨some (applyNilDispatchLabel next), nextVar, nextStk⟩)
      rw [applyNil_stepAux_redirect]
      cases TM2.stepAux ((applyNilMicroProg P pc).code label) var stk with
      | mk nextLabel nextVar nextStk => cases nextLabel <;> rfl

private theorem applyNil_micro_cfgRun {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P)
    (hfetch : fetch P pc = .apply .nil 0)
    (hnext : advance pc 1 = some next) (time : Nat)
    (cfg out : (compile (applyNilMicroProg P pc)).Cfg)
    (run : cfgRun (applyNilMicroProg P pc) cfg time = some out) :
    cfgRun (applyNilWholeDispatcher P) (embedApplyNilCfg P pc next cfg) time =
      some (embedApplyNilCfg P pc next out) := by
  induction time generalizing out with
  | zero =>
      have hout : cfg = out := Option.some.inj run
      subst out
      rfl
  | succ time ih =>
      rw [show time + 1 = time.succ by omega, Nat.succ_eq_add_one, cfgRun_succ] at run ⊢
      cases hprefix : cfgRun (applyNilMicroProg P pc) cfg time with
      | none => simp [hprefix] at run
      | some middle =>
          have hstep : (compile (applyNilMicroProg P pc)).step middle = some out := by
            simpa [hprefix] using run
          rw [ih middle hprefix]
          exact applyNil_micro_step P pc next hfetch hnext hstep

private theorem applyNil_iterate_none {L : Layout} (Q : Prog L) (time : Nat) :
    (fun current => current.bind (compile Q).step)^[time] none = none := by
  induction time with
  | zero => rfl
  | succ time ih => rw [Function.iterate_succ_apply]; exact ih

private theorem applyNil_cfgRun_succ_front {L : Layout} (Q : Prog L)
    (cfg : (compile Q).Cfg) (time : Nat) :
    cfgRun Q cfg (time + 1) =
      ((compile Q).step cfg).bind fun next => cfgRun Q next time := by
  rw [cfgRun, show time + 1 = time.succ by omega, Function.iterate_succ_apply]
  cases hstep : (compile Q).step cfg with
  | some next => simp only [Option.bind_some, hstep]; rfl
  | none =>
      simp only [Option.bind_some, hstep, Option.bind_none]
      exact applyNil_iterate_none Q time

private theorem applyNil_dispatch_step {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P)
    (hfetch : fetch P pc = .apply .nil 0)
    (input output : List Bool) (env values : List V) (frames : List (Frame P)) :
    (compile (applyNilWholeDispatcher P)).step
        (applyNilWholeCfg P pc input output env values frames) =
      some (embedApplyNilCfg P pc next
        (startCfg (applyNilMicroProg P pc)
          (vmBoundaryStacks P input output env values frames))) := by
  simp only [compile_step, Turing.TM2.step, applyNilWholeCfg]
  have hcode : (applyNilWholeDispatcher P).code (applyNilDispatchLabel pc) =
      TM2.Stmt.goto (fun _ =>
        applyNilMicroLabel ⟨pc, (applyNilMicroProg P pc).main⟩) := by
    simp [applyNilWholeDispatcher, applyNilDispatchLabel, hfetch]
  rw [hcode]
  rfl

private theorem applyNil_embed_boundary {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (input output : List Bool)
    (env values : List V) (frames : List (Frame P)) :
    embedDataStacks P (dataStacks input output env values [] [] 0)
        (encodeFrames P frames) =
      vmBoundaryStacks P input output env values frames := by
  funext key
  cases key <;>
    simp [embedDataStacks, dataStacks, vmBoundaryStacks, vmStacks, encodeValues]
  all_goals rfl

theorem applyNilWholeDispatcher_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P)
    (input output : List Bool) (env values : List V) (frames : List (Frame P))
    (hfetch : fetch P pc = .apply .nil 0)
    (hnext : advance pc 1 = some next) :
    cfgRun (applyNilWholeDispatcher P)
      (applyNilWholeCfg P pc input output env values frames)
      ((encodeV (.list [])).length + 2) =
    some (applyNilWholeCfg P next input output env (.list [] :: values) frames) := by
  have dataExec := pushLitProg_exec (.list []) input output env values
  have liftedExec := liftDataProg_exec P dataExec (frames := encodeFrames P frames)
  have localRun : machineRun (applyNilMicroProg P pc)
      (vmBoundaryStacks P input output env values frames)
      ((encodeV (.list [])).length + 1) =
      some (haltCfg (applyNilMicroProg P pc)
        (vmBoundaryStacks P input output env (.list [] :: values) frames)) := by
    have hprog : applyNilMicroProg P pc =
        liftDataProg P (pushLitProg (.list [])) := by
      simp [applyNilMicroProg, pushLitProg, hfetch]
    rw [hprog]
    rw [← applyNil_embed_boundary P input output env values frames,
      ← applyNil_embed_boundary P input output env (.list [] :: values) frames]
    exact liftedExec.1
  have microRun := applyNil_micro_cfgRun P pc next hfetch hnext
    ((encodeV (.list [])).length + 1)
    (startCfg (applyNilMicroProg P pc)
      (vmBoundaryStacks P input output env values frames))
    (haltCfg (applyNilMicroProg P pc)
      (vmBoundaryStacks P input output env (.list [] :: values) frames))
    localRun
  rw [show (encodeV (.list [])).length + 2 =
      ((encodeV (.list [])).length + 1) + 1 by omega,
    applyNil_cfgRun_succ_front]
  rw [applyNil_dispatch_step P pc next hfetch input output env values frames]
  simpa [embedApplyNilCfg, haltCfg, applyNilWholeCfg, applyNilMicroProg,
    liftDataProg, pushLitProg, writeTokensProg] using microRun

private theorem applyNil_local_exec {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (input output : List Bool)
    (env values : List V) (frames : List (Frame P))
    (hfetch : fetch P pc = .apply .nil 0) :
    Exec (applyNilMicroProg P pc)
      (vmBoundaryStacks P input output env values frames)
      (vmBoundaryStacks P input output env (.list [] :: values) frames)
      ((encodeV (.list [])).length + 1)
      (total (vmLayout P) (vmBoundaryStacks P input output env values frames) +
        (encodeV (.list [])).length) := by
  have dataExec := pushLitProg_exec (.list []) input output env values
  have liftedExec := liftDataProg_exec P dataExec (frames := encodeFrames P frames)
  rw [applyNil_embed_boundary P input output env values frames,
    applyNil_embed_boundary P input output env (.list [] :: values) frames] at liftedExec
  have hspace :
      total dataLayout (dataStacks input output env values [] [] 0) +
          (encodeV (.list [])).length + (encodeFrames P frames).length =
        total (vmLayout P) (vmBoundaryStacks P input output env values frames) +
          (encodeV (.list [])).length := by
    rw [vmBoundaryStacks_total_eq_data, encodeFrames_length]
    omega
  rw [hspace] at liftedExec
  have hprog : applyNilMicroProg P pc =
      liftDataProg P (pushLitProg (.list [])) := by
    simp [applyNilMicroProg, pushLitProg, hfetch]
  rw [hprog]
  exact liftedExec

/-- Exact peak-space bound for the complete dispatch-plus-micro macro. -/
theorem applyNilWholeDispatcher_space {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P)
    (input output : List Bool) (env values : List V) (frames : List (Frame P))
    (hfetch : fetch P pc = .apply .nil 0)
    (hnext : advance pc 1 = some next)
    (elapsed : Nat) (cfg : (compile (applyNilWholeDispatcher P)).Cfg)
    (htime : elapsed ≤ (encodeV (.list [])).length + 2)
    (hrun : cfgRun (applyNilWholeDispatcher P)
      (applyNilWholeCfg P pc input output env values frames) elapsed = some cfg) :
    total (vmLayout P) cfg.stk ≤
      total (vmLayout P) (vmBoundaryStacks P input output env values frames) +
        (encodeV (.list [])).length := by
  let initial := vmBoundaryStacks P input output env values frames
  let final := vmBoundaryStacks P input output env (.list [] :: values) frames
  have localExec : Exec (applyNilMicroProg P pc) initial final
      ((encodeV (.list [])).length + 1)
      (total (vmLayout P) initial + (encodeV (.list [])).length) := by
    exact applyNil_local_exec P pc input output env values frames hfetch
  cases elapsed with
  | zero =>
      have hcfg : cfg = applyNilWholeCfg P pc input output env values frames :=
        Option.some.inj hrun.symm
      subst cfg
      simp [applyNilWholeCfg]
  | succ elapsed =>
      have helapsed : elapsed ≤ (encodeV (.list [])).length + 1 := by omega
      rw [applyNil_cfgRun_succ_front,
        applyNil_dispatch_step P pc next hfetch input output env values frames] at hrun
      cases hlocal : cfgRun (applyNilMicroProg P pc)
          (startCfg (applyNilMicroProg P pc) initial) elapsed with
      | none =>
          have hnone : machineRun (applyNilMicroProg P pc) initial elapsed = none := hlocal
          have hlate := machineRun_none_of_le (applyNilMicroProg P pc) initial
            hnone helapsed
          rw [localExec.1] at hlate
          contradiction
      | some localCfg =>
          have hwhole := applyNil_micro_cfgRun P pc next hfetch hnext elapsed
            (startCfg (applyNilMicroProg P pc) initial) localCfg hlocal
          have hcfg : cfg = embedApplyNilCfg P pc next localCfg := by
            exact Option.some.inj (hwhole.symm.trans hrun).symm
          subst cfg
          have hbound := localExec.2 elapsed localCfg hlocal
          rcases localCfg with ⟨label, var, stk⟩
          cases label <;> exact hbound

end RegisterAutomata.PSpace.Lang.Runtime
