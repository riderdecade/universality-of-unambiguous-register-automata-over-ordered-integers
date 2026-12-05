import RegisterAutomata.PSpace.Machine.Snippet
import RegisterAutomata.PSpace.Lang.Runtime.VMLayoutLift
import RegisterAutomata.PSpace.Lang.Runtime.LoadN

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

/-- The load micro-program selected by one concrete bytecode PC. -/
def selectedLoadProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) : Prog (vmLayout P) :=
  match fetch P pc with
  | .load index => liftDataProg P (loadProg index)
  | _ => liftDataProg P (loadProg 0)

abbrev LoadDispatcherLabel {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (selected : PC P) :=
  PC P ⊕ ((selectedLoadProg P selected).Label ⊕ Unit)

private def loadDispatchLabel {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {selected : PC P} (pc : PC P) :
    LoadDispatcherLabel P selected := .inl pc

private def loadMicroLabel {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {selected : PC P}
    (label : (selectedLoadProg P selected).Label) :
    LoadDispatcherLabel P selected := .inr (.inl label)

private def loadFailLabel {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {selected : PC P} : LoadDispatcherLabel P selected :=
  .inr (.inr ())

/-- Selected-PC, load-only dispatcher. -/
def loadDispatcher {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (selected : PC P) : Prog (vmLayout P) where
  Label := LoadDispatcherLabel P selected
  Var := (selectedLoadProg P selected).Var
  main := loadDispatchLabel selected
  initial := (selectedLoadProg P selected).initial
  code
    | .inl pc =>
        if _hpc : pc = selected then
          match fetch P selected with
          | .load _ => .goto fun _ => loadMicroLabel (selectedLoadProg P selected).main
          | _ => .goto fun _ => loadFailLabel
        else .goto fun _ => loadFailLabel
    | .inr (.inl label) =>
        match fetch P selected with
        | .load _ =>
            match advance selected 1 with
            | some next => redirectHalt loadMicroLabel (loadDispatchLabel next)
                ((selectedLoadProg P selected).code label)
            | none => redirectHalt loadMicroLabel loadFailLabel
                ((selectedLoadProg P selected).code label)
        | _ => .goto fun _ => loadFailLabel
    | .inr (.inr _) => .goto fun _ => loadFailLabel

def loadDispatchCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (selected current : PC P) (env values : List V)
    (frames : List (Frame P)) : (compile (loadDispatcher P selected)).Cfg where
  l := some (loadDispatchLabel current)
  var := (selectedLoadProg P selected).initial
  stk := vmBoundaryStacks P [] [] env values frames

private def embedLoadCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (selected next : PC P) :
    (compile (selectedLoadProg P selected)).Cfg →
      (compile (loadDispatcher P selected)).Cfg
  | ⟨some label, var, stk⟩ => ⟨some (loadMicroLabel label), var, stk⟩
  | ⟨none, var, stk⟩ => ⟨some (loadDispatchLabel next), var, stk⟩

private theorem load_stepAux_redirect {L : Layout}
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

private theorem selected_load_step {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (selected next : PC P) (index : Nat)
    (hfetch : fetch P selected = .load index)
    (hnext : advance selected 1 = some next)
    {cfg out : (compile (selectedLoadProg P selected)).Cfg}
    (hstep : (compile (selectedLoadProg P selected)).step cfg = some out) :
    (compile (loadDispatcher P selected)).step
        (embedLoadCfg P selected next cfg) =
      some (embedLoadCfg P selected next out) := by
  rcases cfg with ⟨label, var, stk⟩
  cases label with
  | none => simp [Turing.TM2.step] at hstep
  | some label =>
      simp only [compile_step, Turing.TM2.step, embedLoadCfg]
      have hout := Option.some.inj hstep
      subst out
      simp only [loadDispatcher, hfetch, hnext]
      change some (TM2.stepAux
        (redirectHalt loadMicroLabel (loadDispatchLabel next)
          ((selectedLoadProg P selected).code label)) var stk) = _
      change some (TM2.stepAux
        (redirectHalt loadMicroLabel (loadDispatchLabel next)
          ((selectedLoadProg P selected).code label)) var stk) =
        some (match TM2.stepAux ((selectedLoadProg P selected).code label) var stk with
          | ⟨some nextLabel, nextVar, nextStk⟩ =>
              ⟨some (loadMicroLabel nextLabel), nextVar, nextStk⟩
          | ⟨none, nextVar, nextStk⟩ =>
              ⟨some (loadDispatchLabel next), nextVar, nextStk⟩)
      rw [load_stepAux_redirect]
      cases TM2.stepAux ((selectedLoadProg P selected).code label) var stk with
      | mk nextLabel nextVar nextStk => cases nextLabel <;> rfl

private theorem selected_load_cfgRun {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (selected next : PC P) (index : Nat)
    (hfetch : fetch P selected = .load index)
    (hnext : advance selected 1 = some next) (time : Nat)
    (cfg out : (compile (selectedLoadProg P selected)).Cfg)
    (run : cfgRun (selectedLoadProg P selected) cfg time = some out) :
    cfgRun (loadDispatcher P selected) (embedLoadCfg P selected next cfg) time =
      some (embedLoadCfg P selected next out) := by
  induction time generalizing out with
  | zero =>
      have hout : cfg = out := Option.some.inj run
      subst out
      rfl
  | succ time ih =>
      rw [show time + 1 = time.succ by omega, Nat.succ_eq_add_one, cfgRun_succ] at run ⊢
      cases hprefix : cfgRun (selectedLoadProg P selected) cfg time with
      | none => simp [hprefix] at run
      | some middle =>
          have hstep : (compile (selectedLoadProg P selected)).step middle = some out := by
            simpa [hprefix] using run
          rw [ih middle hprefix]
          exact selected_load_step P selected next index hfetch hnext hstep

private theorem load_iterate_none {L : Layout} (Q : Prog L) (time : Nat) :
    (fun current => current.bind (compile Q).step)^[time] none = none := by
  induction time with
  | zero => rfl
  | succ time ih =>
      rw [Function.iterate_succ_apply]
      exact ih

private theorem load_cfgRun_succ_front {L : Layout} (Q : Prog L)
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
      exact load_iterate_none Q time

private theorem load_dispatch_step {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (selected next : PC P) (index : Nat)
    (hfetch : fetch P selected = .load index)
    (env values : List V) (frames : List (Frame P)) :
    (compile (loadDispatcher P selected)).step
        (loadDispatchCfg P selected selected env values frames) =
      some (embedLoadCfg P selected next
        (startCfg (selectedLoadProg P selected)
          (vmBoundaryStacks P [] [] env values frames))) := by
  simp only [compile_step, Turing.TM2.step, loadDispatchCfg]
  have hcode : (loadDispatcher P selected).code (loadDispatchLabel selected) =
      TM2.Stmt.goto (fun _ => loadMicroLabel (selectedLoadProg P selected).main) := by
    simp [loadDispatcher, loadDispatchLabel, selectedLoadProg, hfetch]
  rw [hcode]
  rfl

private theorem load_embed_boundary {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (env values : List V)
    (frames : List (Frame P)) :
    embedDataStacks P (dataStacks [] [] env values [] [] 0)
        (encodeFrames P frames) =
      vmBoundaryStacks P [] [] env values frames := by
  funext key
  cases key <;>
    simp [embedDataStacks, dataStacks, vmBoundaryStacks, vmStacks, encodeValues]
  all_goals rfl

/-- Exact selected-PC macro theorem.  The `+ 3` is the load program's exact
`+ 2` (including its halt) plus one dispatcher-entry step. -/
theorem loadDispatcher_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (selected next : PC P) (index : Nat)
    (pre : List V) (value : V) (suffix values : List V)
    (frames : List (Frame P))
    (hfetch : fetch P selected = .load index)
    (hindex : index = pre.length)
    (hnext : advance selected 1 = some next) :
    cfgRun (loadDispatcher P selected)
      (loadDispatchCfg P selected selected (pre ++ value :: suffix) values frames)
      (2 * encodedValuesSize pre + 3 * (encodeV value).length + 3) =
    some (loadDispatchCfg P selected next (pre ++ value :: suffix)
      (value :: values) frames) := by
  subst index
  have dataExec := loadProg_exec pre value suffix values
  have liftedExec := liftDataProg_exec P dataExec (frames := encodeFrames P frames)
  have localRun : machineRun (selectedLoadProg P selected)
      (vmBoundaryStacks P [] [] (pre ++ value :: suffix) values frames)
      (2 * encodedValuesSize pre + 3 * (encodeV value).length + 2) =
      some (haltCfg (selectedLoadProg P selected)
        (vmBoundaryStacks P [] [] (pre ++ value :: suffix)
          (value :: values) frames)) := by
    have hprog : selectedLoadProg P selected =
        liftDataProg P (loadProg pre.length) := by
      simp [selectedLoadProg, hfetch]
    rw [hprog]
    rw [← load_embed_boundary P (pre ++ value :: suffix) values frames,
      ← load_embed_boundary P (pre ++ value :: suffix) (value :: values) frames]
    exact liftedExec.1
  have microRun := selected_load_cfgRun P selected next pre.length hfetch hnext
    (2 * encodedValuesSize pre + 3 * (encodeV value).length + 2)
    (startCfg (selectedLoadProg P selected)
      (vmBoundaryStacks P [] [] (pre ++ value :: suffix) values frames))
    (haltCfg (selectedLoadProg P selected)
      (vmBoundaryStacks P [] [] (pre ++ value :: suffix) (value :: values) frames))
    localRun
  rw [show 2 * encodedValuesSize pre + 3 * (encodeV value).length + 3 =
      (2 * encodedValuesSize pre + 3 * (encodeV value).length + 2) + 1 by omega,
    load_cfgRun_succ_front]
  rw [load_dispatch_step P selected next pre.length hfetch
    (pre ++ value :: suffix) values frames]
  simpa [embedLoadCfg, haltCfg, loadDispatchCfg] using microRun

end RegisterAutomata.PSpace.Lang.Runtime
