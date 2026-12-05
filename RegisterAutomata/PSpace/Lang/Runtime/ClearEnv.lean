import RegisterAutomata.PSpace.Lang.Runtime.VMEncoding
import RegisterAutomata.PSpace.Machine.StmtSpace

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

inductive ClearEnvLabel
  | clear
  deriving Fintype, DecidableEq

/-- A fixed finite transducer which removes every token from the environment
stack and leaves all other VM stacks unchanged. -/
def clearEnvProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := ClearEnvLabel
  Var := Bool
  main := .clear
  initial := false
  code
    | .clear =>
        TM2.Stmt.peek .env (fun _ tok => tok.isSome)
          (TM2.Stmt.branch id
            (TM2.Stmt.pop .env (fun var _ => var)
              (TM2.Stmt.load (fun _ => false)
                (TM2.Stmt.goto fun _ => .clear)))
            TM2.Stmt.halt)

private def clearEnvStacks {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List VTok)
    (frames : List (FrameTok P)) : Stacks (vmLayout P)
  | .input => input
  | .output => output
  | .env => env
  | .values => values
  | .restore | .copy | .depth => []
  | .frames => frames

private abbrev ClearEnvCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) := (compile (clearEnvProg P)).Cfg

private def clearEnvCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (label : Option ClearEnvLabel)
    (input output : List Bool) (env values : List VTok)
    (frames : List (FrameTok P)) : ClearEnvCfg P where
  l := label
  var := false
  stk := clearEnvStacks P input output env values frames

private theorem step_cons {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (tok : VTok) (input output : List Bool)
    (env values : List VTok) (frames : List (FrameTok P)) :
    (compile (clearEnvProg P)).step
      (clearEnvCfg P (some .clear) input output (tok :: env) values frames) =
    some (clearEnvCfg P (some .clear) input output env values frames) := by
  simp [clearEnvProg, clearEnvCfg, clearEnvStacks, compile, vmLayout,
    VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_nil {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (values : List VTok)
    (frames : List (FrameTok P)) :
    (compile (clearEnvProg P)).step
      (clearEnvCfg P (some .clear) input output [] values frames) =
    some (clearEnvCfg P none input output [] values frames) := by
  simp [clearEnvProg, clearEnvCfg, clearEnvStacks, compile, vmLayout,
    VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  change @some (ClearEnvCfg P) _ = @some (ClearEnvCfg P) _
  rfl

private def clearEnvRunFrom {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (cfg : ClearEnvCfg P) (time : Nat) : Option (ClearEnvCfg P) :=
  ((fun current => current.bind (compile (clearEnvProg P)).step)^[time]) (some cfg)

private theorem runFrom_one {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {a b : ClearEnvCfg P}
    (step : (compile (clearEnvProg P)).step a = some b) :
    clearEnvRunFrom P a 1 = some b := by
  simpa [clearEnvRunFrom] using step

private theorem runFrom_add {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {a b c : ClearEnvCfg P} {first second : Nat}
    (left : clearEnvRunFrom P a first = some b)
    (right : clearEnvRunFrom P b second = some c) :
    clearEnvRunFrom P a (first + second) = some c := by
  rw [clearEnvRunFrom, Nat.add_comm, Function.iterate_add_apply]
  rw [show (fun current => current.bind (compile (clearEnvProg P)).step)^[first]
      (some a) = some b by simpa [clearEnvRunFrom] using left]
  simpa [clearEnvRunFrom] using right

private theorem clear_all {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (tokens : List VTok) (input output : List Bool)
    (values : List VTok) (frames : List (FrameTok P)) :
    clearEnvRunFrom P
      (clearEnvCfg P (some .clear) input output tokens values frames)
      tokens.length =
    some (clearEnvCfg P (some .clear) input output [] values frames) := by
  induction tokens with
  | nil => simp [clearEnvRunFrom, clearEnvCfg]
  | cons tok tokens ih =>
      rw [List.length_cons, show tokens.length + 1 = 1 + tokens.length by omega]
      exact runFrom_add (runFrom_one (step_cons P tok input output tokens values frames)) ih

private theorem boundary_as_clearEnvStacks
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List V)
    (frames : List (Frame P)) :
    vmBoundaryStacks P input output env values frames =
      clearEnvStacks P input output (encodeValues env) (encodeValues values)
        (encodeFrames P frames) := by
  funext key
  cases key <;> rfl

theorem clearEnv_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List V)
    (frames : List (Frame P)) :
    machineRun (clearEnvProg P)
      (vmBoundaryStacks P input output env values frames)
      ((encodeValues env).length + 1) =
    some (haltCfg (clearEnvProg P)
      (vmBoundaryStacks P input output [] values frames)) := by
  rw [boundary_as_clearEnvStacks, boundary_as_clearEnvStacks]
  change clearEnvRunFrom P
    (clearEnvCfg P (some .clear) input output (encodeValues env)
      (encodeValues values) (encodeFrames P frames))
    ((encodeValues env).length + 1) = _
  exact runFrom_add
    (clear_all P (encodeValues env) input output (encodeValues values)
      (encodeFrames P frames))
    (runFrom_one (step_nil P input output (encodeValues values) (encodeFrames P frames)))

theorem clearEnv_after_halt {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List V)
    (frames : List (Frame P)) :
    machineRun (clearEnvProg P)
      (vmBoundaryStacks P input output env values frames)
      ((encodeValues env).length + 2) = none := by
  rw [show (encodeValues env).length + 2 =
      ((encodeValues env).length + 1) + 1 by omega,
    machineRun_succ, clearEnv_run]
  rfl

private theorem clearEnv_code_maxPushes
    {F : Type} [Fintype F] [DecidableEq F] (P : Program F) :
    ((clearEnvProg P).code .clear).maxPushes = 0 := by
  rfl

private theorem clearEnv_step_total_le
    {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {cfg cfg' : ClearEnvCfg P}
    (step : (compile (clearEnvProg P)).step cfg = some cfg') :
    total (vmLayout P) cfg'.stk ≤ total (vmLayout P) cfg.stk := by
  rcases cfg with ⟨label, var, stk⟩
  change total (vmLayout P) cfg'.stk ≤ total (vmLayout P) stk
  cases label with
  | none => simp [Turing.TM2.step] at step
  | some label =>
      cases label
      have bound := prog_step_total_le (clearEnvProg P) .clear var stk cfg' step
      simpa [clearEnv_code_maxPushes P] using bound

private theorem clearEnv_total_at
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (initial : Stacks (vmLayout P))
    (time : Nat) (cfg : ClearEnvCfg P)
    (run : machineRun (clearEnvProg P) initial time = some cfg) :
    total (vmLayout P) cfg.stk ≤ total (vmLayout P) initial := by
  induction time generalizing cfg with
  | zero =>
      rw [machineRun_zero] at run
      have hc := Option.some.inj run
      subst cfg
      rfl
  | succ time ih =>
      rw [machineRun_succ] at run
      cases previous : machineRun (clearEnvProg P) initial time with
      | none => simp [previous] at run
      | some before =>
          have step : (compile (clearEnvProg P)).step before = some cfg := by
            simpa [previous] using run
          exact (clearEnv_step_total_le step).trans (ih before previous)

theorem clearEnv_exec {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List V)
    (frames : List (Frame P)) :
    Exec (clearEnvProg P)
      (vmBoundaryStacks P input output env values frames)
      (vmBoundaryStacks P input output [] values frames)
      ((encodeValues env).length + 1)
      (total (vmLayout P) (vmBoundaryStacks P input output env values frames)) := by
  constructor
  · exact clearEnv_run P input output env values frames
  · intro time cfg run
    exact clearEnv_total_at P
      (vmBoundaryStacks P input output env values frames) time cfg run

end RegisterAutomata.PSpace.Lang.Runtime
