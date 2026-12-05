import RegisterAutomata.PSpace.Lang.Runtime.LoadDispatcher

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

abbrev WholeLoadMicroLabel {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) :=
  Σ pc : PC P, (selectedLoadProg P pc).Label

abbrev WholeLoadVar {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) :=
  Σ pc : PC P, (selectedLoadProg P pc).Var

abbrev LoadWholeLabel {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) :=
  PC P ⊕ (WholeLoadMicroLabel P ⊕ Unit)

private def wholeLoadDispatchLabel {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (pc : PC P) : LoadWholeLabel P := .inl pc

private def wholeLoadMicroLabel {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (micro : WholeLoadMicroLabel P) : LoadWholeLabel P :=
  .inr (.inl micro)

private def wholeLoadFailLabel {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} : LoadWholeLabel P := .inr (.inr ())

private def wholeLoadInitialVar {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) : WholeLoadVar P :=
  ⟨pc, (selectedLoadProg P pc).initial⟩

private instance wholeLoadVarInhabited {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Inhabited (WholeLoadVar P) :=
  ⟨wholeLoadInitialVar P (entryPC P P.main)⟩

private def wholeLoadVarAt {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (var : WholeLoadVar P) :
    (selectedLoadProg P pc).Var :=
  if h : var.1 = pc then h ▸ var.2 else (selectedLoadProg P pc).initial

@[simp] private theorem wholeLoadVarAt_self {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (pc : PC P)
    (var : (selectedLoadProg P pc).Var) :
    wholeLoadVarAt P pc ⟨pc, var⟩ = var := by
  simp [wholeLoadVarAt]

/-- Lift one PC-specific load statement into the global dependent variable and
label spaces.  A local halt resets the dependent variable to the next PC's
initial value and reaches that dispatch boundary in the same machine step. -/
private def liftWholeLoadStmt {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (exit : Option (PC P)) :
    TM2.Stmt (vmLayout P).Γ (selectedLoadProg P pc).Label
        (selectedLoadProg P pc).Var →
      TM2.Stmt (vmLayout P).Γ (LoadWholeLabel P) (WholeLoadVar P)
  | .push key value next =>
      .push key (fun var => value (wholeLoadVarAt P pc var))
        (liftWholeLoadStmt P pc exit next)
  | .peek key update next =>
      .peek key (fun var tok => ⟨pc, update (wholeLoadVarAt P pc var) tok⟩)
        (liftWholeLoadStmt P pc exit next)
  | .pop key update next =>
      .pop key (fun var tok => ⟨pc, update (wholeLoadVarAt P pc var) tok⟩)
        (liftWholeLoadStmt P pc exit next)
  | .load update next =>
      .load (fun var => ⟨pc, update (wholeLoadVarAt P pc var)⟩)
        (liftWholeLoadStmt P pc exit next)
  | .branch test yes no =>
      .branch (fun var => test (wholeLoadVarAt P pc var))
        (liftWholeLoadStmt P pc exit yes) (liftWholeLoadStmt P pc exit no)
  | .goto next =>
      .goto fun var => wholeLoadMicroLabel ⟨pc, next (wholeLoadVarAt P pc var)⟩
  | .halt =>
      match exit with
      | some next =>
          .load (fun _ => wholeLoadInitialVar P next)
            (.goto fun _ => wholeLoadDispatchLabel next)
      | none => .goto fun _ => wholeLoadFailLabel

/-- Fixed-program, all-PC, load-only dispatcher. -/
def loadWholeDispatcher {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := LoadWholeLabel P
  Var := WholeLoadVar P
  main := wholeLoadDispatchLabel (entryPC P P.main)
  initial := wholeLoadInitialVar P (entryPC P P.main)
  code
    | .inl pc =>
        match fetch P pc with
        | .load _ =>
            .load (fun _ => wholeLoadInitialVar P pc)
              (.goto fun _ => wholeLoadMicroLabel ⟨pc, (selectedLoadProg P pc).main⟩)
        | _ => .goto fun _ => wholeLoadFailLabel
    | .inr (.inl ⟨pc, label⟩) =>
        match fetch P pc with
        | .load _ =>
            match advance pc 1 with
            | some next => liftWholeLoadStmt P pc (some next)
                ((selectedLoadProg P pc).code label)
            | none => liftWholeLoadStmt P pc none
                ((selectedLoadProg P pc).code label)
        | _ => .goto fun _ => wholeLoadFailLabel
    | .inr (.inr _) => .goto fun _ => wholeLoadFailLabel

def loadWholeCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (current : PC P) (env values : List V)
    (frames : List (Frame P)) : (compile (loadWholeDispatcher P)).Cfg where
  l := some (wholeLoadDispatchLabel current)
  var := wholeLoadInitialVar P current
  stk := vmBoundaryStacks P [] [] env values frames

private def embedWholeLoadCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) :
    (compile (selectedLoadProg P pc)).Cfg →
      (compile (loadWholeDispatcher P)).Cfg
  | ⟨some label, var, stk⟩ =>
      ⟨some (wholeLoadMicroLabel ⟨pc, label⟩), ⟨pc, var⟩, stk⟩
  | ⟨none, _, stk⟩ =>
      ⟨some (wholeLoadDispatchLabel next), wholeLoadInitialVar P next, stk⟩

private theorem stepAux_liftWholeLoadStmt {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (pc next : PC P)
    (stmt : TM2.Stmt (vmLayout P).Γ (selectedLoadProg P pc).Label
      (selectedLoadProg P pc).Var)
    (var : (selectedLoadProg P pc).Var) (stk : Stacks (vmLayout P)) :
    TM2.stepAux (liftWholeLoadStmt P pc (some next) stmt) ⟨pc, var⟩ stk =
      embedWholeLoadCfg P pc next (TM2.stepAux stmt var stk) := by
  induction stmt generalizing var stk with
  | push key value rest ih =>
      simp only [liftWholeLoadStmt, Turing.TM2.stepAux, wholeLoadVarAt_self]
      convert ih var (Function.update stk key (value var :: stk key)) using 1
      congr
  | peek key update rest ih =>
      simp only [liftWholeLoadStmt, Turing.TM2.stepAux, wholeLoadVarAt_self]
      convert ih (update var (stk key).head?) stk using 1
      congr
  | pop key update rest ih =>
      simp only [liftWholeLoadStmt, Turing.TM2.stepAux, wholeLoadVarAt_self]
      convert ih (update var (stk key).head?)
        (Function.update stk key (stk key).tail) using 1
      congr
  | load update rest ih =>
      simpa [liftWholeLoadStmt, Turing.TM2.stepAux] using ih (update var) stk
  | branch test yes no ihYes ihNo =>
      cases htest : test var <;>
        simp [liftWholeLoadStmt, Turing.TM2.stepAux, htest, ihYes, ihNo]
  | goto rest =>
      simp only [liftWholeLoadStmt, Turing.TM2.stepAux, wholeLoadVarAt_self,
        embedWholeLoadCfg]
      congr
  | halt =>
      simp only [liftWholeLoadStmt, Turing.TM2.stepAux, embedWholeLoadCfg]
      congr

private theorem whole_load_step {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (index : Nat)
    (hfetch : fetch P pc = .load index)
    (hnext : advance pc 1 = some next)
    {cfg out : (compile (selectedLoadProg P pc)).Cfg}
    (hstep : (compile (selectedLoadProg P pc)).step cfg = some out) :
    (compile (loadWholeDispatcher P)).step (embedWholeLoadCfg P pc next cfg) =
      some (embedWholeLoadCfg P pc next out) := by
  rcases cfg with ⟨label, var, stk⟩
  cases label with
  | none => simp [Turing.TM2.step] at hstep
  | some label =>
      simp only [compile_step, Turing.TM2.step, embedWholeLoadCfg]
      have hout := Option.some.inj hstep
      subst out
      simp only [wholeLoadMicroLabel, loadWholeDispatcher, hfetch, hnext]
      rw [stepAux_liftWholeLoadStmt]
      rfl

private theorem whole_load_cfgRun {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (index : Nat)
    (hfetch : fetch P pc = .load index)
    (hnext : advance pc 1 = some next) (time : Nat)
    (cfg out : (compile (selectedLoadProg P pc)).Cfg)
    (run : cfgRun (selectedLoadProg P pc) cfg time = some out) :
    cfgRun (loadWholeDispatcher P) (embedWholeLoadCfg P pc next cfg) time =
      some (embedWholeLoadCfg P pc next out) := by
  induction time generalizing out with
  | zero =>
      have hout : cfg = out := Option.some.inj run
      subst out
      rfl
  | succ time ih =>
      rw [show time + 1 = time.succ by omega, Nat.succ_eq_add_one, cfgRun_succ] at run ⊢
      cases hprefix : cfgRun (selectedLoadProg P pc) cfg time with
      | none => simp [hprefix] at run
      | some middle =>
          have hstep : (compile (selectedLoadProg P pc)).step middle = some out := by
            simpa [hprefix] using run
          rw [ih middle hprefix]
          exact whole_load_step P pc next index hfetch hnext hstep

private theorem whole_load_iterate_none {L : Layout} (Q : Prog L) (time : Nat) :
    (fun current => current.bind (compile Q).step)^[time] none = none := by
  induction time with
  | zero => rfl
  | succ time ih => rw [Function.iterate_succ_apply]; exact ih

private theorem whole_load_cfgRun_succ_front {L : Layout} (Q : Prog L)
    (cfg : (compile Q).Cfg) (time : Nat) :
    cfgRun Q cfg (time + 1) =
      ((compile Q).step cfg).bind fun next => cfgRun Q next time := by
  rw [cfgRun, show time + 1 = time.succ by omega, Function.iterate_succ_apply]
  cases hstep : (compile Q).step cfg with
  | some next => simp only [Option.bind_some, hstep]; rfl
  | none =>
      simp only [Option.bind_some, hstep, Option.bind_none]
      exact whole_load_iterate_none Q time

private theorem whole_load_dispatch_step {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (pc next : PC P) (index : Nat)
    (hfetch : fetch P pc = .load index) (env values : List V)
    (frames : List (Frame P)) :
    (compile (loadWholeDispatcher P)).step
        (loadWholeCfg P pc env values frames) =
      some (embedWholeLoadCfg P pc next
        (startCfg (selectedLoadProg P pc)
          (vmBoundaryStacks P [] [] env values frames))) := by
  simp only [compile_step, Turing.TM2.step, loadWholeCfg]
  have hcode : (loadWholeDispatcher P).code (wholeLoadDispatchLabel pc) =
      TM2.Stmt.load (fun _ => wholeLoadInitialVar P pc)
        (TM2.Stmt.goto fun _ =>
          wholeLoadMicroLabel ⟨pc, (selectedLoadProg P pc).main⟩) := by
    simp [loadWholeDispatcher, wholeLoadDispatchLabel, hfetch]
  rw [hcode]
  rfl

private theorem whole_load_embed_boundary {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (env values : List V)
    (frames : List (Frame P)) :
    embedDataStacks P (dataStacks [] [] env values [] [] 0)
        (encodeFrames P frames) =
      vmBoundaryStacks P [] [] env values frames := by
  funext key
  cases key <;>
    simp [embedDataStacks, dataStacks, vmBoundaryStacks, vmStacks, encodeValues]
  all_goals rfl

/-- Exact all-PC load macro theorem. -/
theorem loadWholeDispatcher_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (index : Nat)
    (pre : List V) (value : V) (suffix values : List V)
    (frames : List (Frame P))
    (hfetch : fetch P pc = .load index)
    (hindex : index = pre.length)
    (hnext : advance pc 1 = some next) :
    cfgRun (loadWholeDispatcher P)
      (loadWholeCfg P pc (pre ++ value :: suffix) values frames)
      (2 * encodedValuesSize pre + 3 * (encodeV value).length + 3) =
    some (loadWholeCfg P next (pre ++ value :: suffix) (value :: values) frames) := by
  subst index
  have dataExec := loadProg_exec pre value suffix values
  have liftedExec := liftDataProg_exec P dataExec (frames := encodeFrames P frames)
  have localRun : machineRun (selectedLoadProg P pc)
      (vmBoundaryStacks P [] [] (pre ++ value :: suffix) values frames)
      (2 * encodedValuesSize pre + 3 * (encodeV value).length + 2) =
      some (haltCfg (selectedLoadProg P pc)
        (vmBoundaryStacks P [] [] (pre ++ value :: suffix)
          (value :: values) frames)) := by
    have hprog : selectedLoadProg P pc = liftDataProg P (loadProg pre.length) := by
      simp [selectedLoadProg, hfetch]
    rw [hprog]
    rw [← whole_load_embed_boundary P (pre ++ value :: suffix) values frames,
      ← whole_load_embed_boundary P (pre ++ value :: suffix) (value :: values) frames]
    exact liftedExec.1
  have microRun := whole_load_cfgRun P pc next pre.length hfetch hnext
    (2 * encodedValuesSize pre + 3 * (encodeV value).length + 2)
    (startCfg (selectedLoadProg P pc)
      (vmBoundaryStacks P [] [] (pre ++ value :: suffix) values frames))
    (haltCfg (selectedLoadProg P pc)
      (vmBoundaryStacks P [] [] (pre ++ value :: suffix) (value :: values) frames))
    localRun
  rw [show 2 * encodedValuesSize pre + 3 * (encodeV value).length + 3 =
      (2 * encodedValuesSize pre + 3 * (encodeV value).length + 2) + 1 by omega,
    whole_load_cfgRun_succ_front]
  rw [whole_load_dispatch_step P pc next pre.length hfetch
    (pre ++ value :: suffix) values frames]
  simpa [embedWholeLoadCfg, haltCfg, loadWholeCfg, wholeLoadInitialVar] using microRun

end RegisterAutomata.PSpace.Lang.Runtime
