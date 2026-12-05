import RegisterAutomata.PSpace.Lang.Runtime.VMEncoding

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

def liftDataKey : DataKey → VMKey
  | .input => .input
  | .output => .output
  | .env => .env
  | .values => .values
  | .restore => .restore
  | .copy => .copy
  | .depth => .depth

def embedDataStacks {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (src : Stacks dataLayout) (frames : List (FrameTok P)) :
    Stacks (vmLayout P)
  | .input => src .input
  | .output => src .output
  | .env => src .env
  | .values => src .values
  | .restore => src .restore
  | .copy => src .copy
  | .depth => src .depth
  | .frames => frames

@[simp] theorem embedDataStacks_frames {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (src : Stacks dataLayout)
    (frames : List (FrameTok P)) :
    embedDataStacks P src frames .frames = frames := rfl

@[simp] theorem embedDataStacks_input {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (src : Stacks dataLayout) (frames : List (FrameTok P)) :
    embedDataStacks P src frames .input = src .input := rfl

@[simp] theorem embedDataStacks_output {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (src : Stacks dataLayout) (frames : List (FrameTok P)) :
    embedDataStacks P src frames .output = src .output := rfl

@[simp] theorem embedDataStacks_env {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (src : Stacks dataLayout) (frames : List (FrameTok P)) :
    embedDataStacks P src frames .env = src .env := rfl

@[simp] theorem embedDataStacks_values {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (src : Stacks dataLayout) (frames : List (FrameTok P)) :
    embedDataStacks P src frames .values = src .values := rfl

@[simp] theorem embedDataStacks_restore {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (src : Stacks dataLayout) (frames : List (FrameTok P)) :
    embedDataStacks P src frames .restore = src .restore := rfl

@[simp] theorem embedDataStacks_copy {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (src : Stacks dataLayout) (frames : List (FrameTok P)) :
    embedDataStacks P src frames .copy = src .copy := rfl

@[simp] theorem embedDataStacks_depth {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (src : Stacks dataLayout) (frames : List (FrameTok P)) :
    embedDataStacks P src frames .depth = src .depth := rfl

@[simp] theorem embedDataStacks_update_input {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (src : Stacks dataLayout)
    (frames : List (FrameTok P)) (xs : List Bool) :
    embedDataStacks P (Function.update src .input xs) frames =
      Function.update (embedDataStacks P src frames) .input xs := by
  funext key
  cases key <;> simp [embedDataStacks, Function.update]

@[simp] theorem embedDataStacks_update_output {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (src : Stacks dataLayout)
    (frames : List (FrameTok P)) (xs : List Bool) :
    embedDataStacks P (Function.update src .output xs) frames =
      Function.update (embedDataStacks P src frames) .output xs := by
  funext key
  cases key <;> simp [embedDataStacks, Function.update]

@[simp] theorem embedDataStacks_update_env {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (src : Stacks dataLayout)
    (frames : List (FrameTok P)) (xs : List VTok) :
    embedDataStacks P (Function.update src .env xs) frames =
      Function.update (embedDataStacks P src frames) .env xs := by
  funext key
  cases key <;> simp [embedDataStacks, Function.update]

@[simp] theorem embedDataStacks_update_values {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (src : Stacks dataLayout)
    (frames : List (FrameTok P)) (xs : List VTok) :
    embedDataStacks P (Function.update src .values xs) frames =
      Function.update (embedDataStacks P src frames) .values xs := by
  funext key
  cases key <;> simp [embedDataStacks, Function.update]

@[simp] theorem embedDataStacks_update_restore {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (src : Stacks dataLayout)
    (frames : List (FrameTok P)) (xs : List VTok) :
    embedDataStacks P (Function.update src .restore xs) frames =
      Function.update (embedDataStacks P src frames) .restore xs := by
  funext key
  cases key <;> simp [embedDataStacks, Function.update]

@[simp] theorem embedDataStacks_update_copy {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (src : Stacks dataLayout)
    (frames : List (FrameTok P)) (xs : List VTok) :
    embedDataStacks P (Function.update src .copy xs) frames =
      Function.update (embedDataStacks P src frames) .copy xs := by
  funext key
  cases key <;> simp [embedDataStacks, Function.update]

@[simp] theorem embedDataStacks_update_depth {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (src : Stacks dataLayout)
    (frames : List (FrameTok P)) (xs : List Unit) :
    embedDataStacks P (Function.update src .depth xs) frames =
      Function.update (embedDataStacks P src frames) .depth xs := by
  funext key
  cases key <;> simp [embedDataStacks, Function.update]

def liftDataStmt {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) {Label Var : Type} :
    TM2.Stmt dataLayout.Γ Label Var →
      TM2.Stmt (vmLayout P).Γ Label Var
  | .push .input value next => .push .input value (liftDataStmt P next)
  | .push .output value next => .push .output value (liftDataStmt P next)
  | .push .env value next => .push .env value (liftDataStmt P next)
  | .push .values value next => .push .values value (liftDataStmt P next)
  | .push .restore value next => .push .restore value (liftDataStmt P next)
  | .push .copy value next => .push .copy value (liftDataStmt P next)
  | .push .depth value next => .push .depth value (liftDataStmt P next)
  | .peek .input update next => .peek .input update (liftDataStmt P next)
  | .peek .output update next => .peek .output update (liftDataStmt P next)
  | .peek .env update next => .peek .env update (liftDataStmt P next)
  | .peek .values update next => .peek .values update (liftDataStmt P next)
  | .peek .restore update next => .peek .restore update (liftDataStmt P next)
  | .peek .copy update next => .peek .copy update (liftDataStmt P next)
  | .peek .depth update next => .peek .depth update (liftDataStmt P next)
  | .pop .input update next => .pop .input update (liftDataStmt P next)
  | .pop .output update next => .pop .output update (liftDataStmt P next)
  | .pop .env update next => .pop .env update (liftDataStmt P next)
  | .pop .values update next => .pop .values update (liftDataStmt P next)
  | .pop .restore update next => .pop .restore update (liftDataStmt P next)
  | .pop .copy update next => .pop .copy update (liftDataStmt P next)
  | .pop .depth update next => .pop .depth update (liftDataStmt P next)
  | .load update next => .load update (liftDataStmt P next)
  | .branch test yes no =>
      .branch test (liftDataStmt P yes) (liftDataStmt P no)
  | .goto next => .goto next
  | .halt => .halt

def liftDataProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (Q : Prog dataLayout) : Prog (vmLayout P) where
  Label := Q.Label
  Var := Q.Var
  main := Q.main
  initial := Q.initial
  code label := liftDataStmt P (Q.code label)

def embedDataCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) {Label Var : Type} (frames : List (FrameTok P)) :
    TM2.Cfg dataLayout.Γ Label Var → TM2.Cfg (vmLayout P).Γ Label Var
  | ⟨label, var, src⟩ =>
      ⟨label, var, embedDataStacks P src frames⟩

private theorem stepAux_liftDataStmt {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) {Label Var : Type}
    (stmt : TM2.Stmt dataLayout.Γ Label Var) (var : Var)
    (src : Stacks dataLayout) (frames : List (FrameTok P)) :
    TM2.stepAux (liftDataStmt P stmt) var (embedDataStacks P src frames) =
      embedDataCfg P frames (TM2.stepAux stmt var src) := by
  induction stmt generalizing var src with
  | push key value next ih =>
      change DataKey at key
      cases key with
      | input =>
          simp only [liftDataStmt, Turing.TM2.stepAux]
          rw [embedDataStacks_input, ← embedDataStacks_update_input]
          exact ih var (Function.update src .input (value var :: src .input))
      | output =>
          simp only [liftDataStmt, Turing.TM2.stepAux]
          rw [embedDataStacks_output, ← embedDataStacks_update_output]
          exact ih var (Function.update src .output (value var :: src .output))
      | env =>
          simp only [liftDataStmt, Turing.TM2.stepAux]
          rw [embedDataStacks_env, ← embedDataStacks_update_env]
          exact ih var (Function.update src .env (value var :: src .env))
      | values =>
          simp only [liftDataStmt, Turing.TM2.stepAux]
          rw [embedDataStacks_values, ← embedDataStacks_update_values]
          exact ih var (Function.update src .values (value var :: src .values))
      | restore =>
          simp only [liftDataStmt, Turing.TM2.stepAux]
          rw [embedDataStacks_restore, ← embedDataStacks_update_restore]
          exact ih var (Function.update src .restore (value var :: src .restore))
      | copy =>
          simp only [liftDataStmt, Turing.TM2.stepAux]
          rw [embedDataStacks_copy, ← embedDataStacks_update_copy]
          exact ih var (Function.update src .copy (value var :: src .copy))
      | depth =>
          simp only [liftDataStmt, Turing.TM2.stepAux]
          rw [embedDataStacks_depth, ← embedDataStacks_update_depth]
          exact ih var (Function.update src .depth (value var :: src .depth))
  | peek key update next ih =>
      change DataKey at key
      cases key with
      | input => simp only [liftDataStmt, Turing.TM2.stepAux, embedDataStacks_input]; exact ih _ _
      | output => simp only [liftDataStmt, Turing.TM2.stepAux, embedDataStacks_output]; exact ih _ _
      | env => simp only [liftDataStmt, Turing.TM2.stepAux, embedDataStacks_env]; exact ih _ _
      | values => simp only [liftDataStmt, Turing.TM2.stepAux, embedDataStacks_values]; exact ih _ _
      | restore => simp only [liftDataStmt, Turing.TM2.stepAux, embedDataStacks_restore]; exact ih _ _
      | copy => simp only [liftDataStmt, Turing.TM2.stepAux, embedDataStacks_copy]; exact ih _ _
      | depth => simp only [liftDataStmt, Turing.TM2.stepAux, embedDataStacks_depth]; exact ih _ _
  | pop key update next ih =>
      change DataKey at key
      cases key with
      | input =>
          simp only [liftDataStmt, Turing.TM2.stepAux, embedDataStacks_input]
          rw [← embedDataStacks_update_input]
          exact ih _ _
      | output =>
          simp only [liftDataStmt, Turing.TM2.stepAux, embedDataStacks_output]
          rw [← embedDataStacks_update_output]
          exact ih _ _
      | env =>
          simp only [liftDataStmt, Turing.TM2.stepAux, embedDataStacks_env]
          rw [← embedDataStacks_update_env]
          exact ih _ _
      | values =>
          simp only [liftDataStmt, Turing.TM2.stepAux, embedDataStacks_values]
          rw [← embedDataStacks_update_values]
          exact ih _ _
      | restore =>
          simp only [liftDataStmt, Turing.TM2.stepAux, embedDataStacks_restore]
          rw [← embedDataStacks_update_restore]
          exact ih _ _
      | copy =>
          simp only [liftDataStmt, Turing.TM2.stepAux, embedDataStacks_copy]
          rw [← embedDataStacks_update_copy]
          exact ih _ _
      | depth =>
          simp only [liftDataStmt, Turing.TM2.stepAux, embedDataStacks_depth]
          rw [← embedDataStacks_update_depth]
          exact ih _ _
  | load update next ih => simpa [liftDataStmt, Turing.TM2.stepAux] using ih (update var) src
  | branch test yes no ihYes ihNo =>
      cases htest : test var <;>
        simp [liftDataStmt, Turing.TM2.stepAux, htest, ihYes, ihNo]
  | goto next => rfl
  | halt => rfl

@[simp] theorem embedDataCfg_start {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (Q : Prog dataLayout) (src : Stacks dataLayout)
    (frames : List (FrameTok P)) :
    embedDataCfg P frames (startCfg Q src) =
      startCfg (liftDataProg P Q) (embedDataStacks P src frames) := rfl

@[simp] theorem embedDataCfg_halt {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (Q : Prog dataLayout) (src : Stacks dataLayout)
    (frames : List (FrameTok P)) :
    embedDataCfg P frames (haltCfg Q src) =
      haltCfg (liftDataProg P Q) (embedDataStacks P src frames) := rfl

theorem step_liftDataProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (Q : Prog dataLayout) (frames : List (FrameTok P))
    (cfg : (compile Q).Cfg) :
    (compile (liftDataProg P Q)).step (embedDataCfg P frames cfg) =
      ((compile Q).step cfg).map (embedDataCfg P frames) := by
  rcases cfg with ⟨label, var, src⟩
  cases label with
  | none => rfl
  | some label =>
      simp only [compile_step, Turing.TM2.step, liftDataProg, embedDataCfg]
      rw [stepAux_liftDataStmt]
      rfl

theorem machineRun_liftDataProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (Q : Prog dataLayout) (src : Stacks dataLayout)
    (frames : List (FrameTok P)) (time : Nat) :
    machineRun (liftDataProg P Q) (embedDataStacks P src frames) time =
      (machineRun Q src time).map (embedDataCfg P frames) := by
  induction time with
  | zero => rfl
  | succ time ih =>
      rw [machineRun_succ, machineRun_succ, ih]
      cases hrun : machineRun Q src time with
      | none => rfl
      | some cfg =>
          simp only [Option.bind_some]
          exact step_liftDataProg P Q frames cfg

private theorem total_embedDataStacks {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (src : Stacks dataLayout)
    (frames : List (FrameTok P)) :
    total (vmLayout P) (embedDataStacks P src frames) =
      total dataLayout src + frames.length := by
  classical
  have hdata : (@Finset.univ DataKey dataLayout.fintypeK : Finset DataKey) =
      {.input, .output, .env, .values, .restore, .copy, .depth} := by
    ext key
    cases key <;> simp
  have hvm : (@Finset.univ VMKey (vmLayout P).fintypeK : Finset VMKey) =
      {.input, .output, .env, .values, .restore, .copy, .depth, .frames} := by
    ext key
    cases key <;> simp
  simp [total, hdata, hvm, dataLayout, vmLayout, embedDataStacks]
  omega

theorem liftDataProg_exec {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) {Q : Prog dataLayout} {initial final : Stacks dataLayout}
    {time space : Nat} (execution : Exec Q initial final time space)
    (frames : List (FrameTok P) := []) :
    Exec (liftDataProg P Q)
      (embedDataStacks P initial frames) (embedDataStacks P final frames)
      time (space + frames.length) := by
  constructor
  · rw [machineRun_liftDataProg, execution.1]
    rfl
  · intro elapsed cfg hrun
    rw [machineRun_liftDataProg] at hrun
    cases hsource : machineRun Q initial elapsed with
    | none =>
        rw [hsource] at hrun
        contradiction
    | some sourceCfg =>
        rw [hsource] at hrun
        have hcfg : cfg = embedDataCfg P frames sourceCfg := by
          exact Option.some.inj hrun.symm
        subst cfg
        change total (vmLayout P) (embedDataStacks P sourceCfg.stk frames) ≤
          space + frames.length
        rw [total_embedDataStacks]
        exact Nat.add_le_add_right (execution.2 elapsed sourceCfg hsource) frames.length

end RegisterAutomata.PSpace.Lang.Runtime
