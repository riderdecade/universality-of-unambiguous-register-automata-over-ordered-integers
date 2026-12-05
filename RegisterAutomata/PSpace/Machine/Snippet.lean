import RegisterAutomata.PSpace.Machine.Exec

namespace RegisterAutomata.PSpace.Machine

open Turing

/-- Replace every machine halt by a jump to an explicit continuation label. -/
def redirectHalt {L : Layout} {OldLabel NewLabel Var : Type}
    (embed : OldLabel → NewLabel) (exit : NewLabel) :
    TM2.Stmt L.Γ OldLabel Var → TM2.Stmt L.Γ NewLabel Var
  | .push key value next =>
      .push key value (redirectHalt embed exit next)
  | .peek key update next =>
      .peek key update (redirectHalt embed exit next)
  | .pop key update next =>
      .pop key update (redirectHalt embed exit next)
  | .load update next =>
      .load update (redirectHalt embed exit next)
  | .branch test yes no =>
      .branch test (redirectHalt embed exit yes) (redirectHalt embed exit no)
  | .goto next => .goto (embed ∘ next)
  | .halt => .goto fun _ => exit

abbrev SnippetLabel {L : Layout} (P : Prog L) := P.Label ⊕ Unit

/-- A program viewed as a composable snippet.  Its old halt boundary becomes
the live label `Sum.inr ()`; that label self-loops until a later construction
replaces it by a continuation. -/
def Prog.toSnippet {L : Layout} (P : Prog L) : Prog L where
  Label := SnippetLabel P
  Var := P.Var
  main := .inl P.main
  initial := P.initial
  code
    | .inl label => redirectHalt Sum.inl (.inr ()) (P.code label)
    | .inr _ => .goto fun _ => .inr ()

def embedSnippetCfg {L : Layout} (P : Prog L) :
    (compile P).Cfg → (compile P.toSnippet).Cfg
  | ⟨some label, var, stk⟩ => ⟨some (.inl label), var, stk⟩
  | ⟨none, var, stk⟩ => ⟨some (.inr ()), var, stk⟩

def snippetExitCfg {L : Layout} (P : Prog L) (stk : Stacks L) :
    (compile P.toSnippet).Cfg where
  l := some (.inr ())
  var := P.initial
  stk := stk

@[simp] theorem embedSnippetCfg_stk {L : Layout} (P : Prog L)
    (cfg : (compile P).Cfg) : (embedSnippetCfg P cfg).stk = cfg.stk := by
  rcases cfg with ⟨label, var, stk⟩
  cases label <;> rfl

private theorem stepAux_redirectHalt {L : Layout} {OldLabel NewLabel Var : Type}
    (embed : OldLabel → NewLabel) (exit : NewLabel)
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

theorem step_toSnippet {L : Layout} (P : Prog L) {cfg out : (compile P).Cfg}
    (step : (compile P).step cfg = some out) :
    (compile P.toSnippet).step (embedSnippetCfg P cfg) =
      some (embedSnippetCfg P out) := by
  rcases cfg with ⟨label, var, stk⟩
  cases label with
  | none => simp [Turing.TM2.step] at step
  | some label =>
      simp only [compile_step, Turing.TM2.step, Prog.toSnippet, embedSnippetCfg]
      have hout := Option.some.inj step
      subst out
      change some (TM2.stepAux
        (redirectHalt Sum.inl (.inr ()) (P.code label)) var stk) =
        some (match TM2.stepAux (P.code label) var stk with
          | ⟨some next, nextVar, nextStk⟩ => ⟨some (.inl next), nextVar, nextStk⟩
          | ⟨none, nextVar, nextStk⟩ => ⟨some (.inr ()), nextVar, nextStk⟩)
      rw [stepAux_redirectHalt]
      cases TM2.stepAux (P.code label) var stk with
      | mk next nextVar nextStk => cases next <;> rfl

@[simp] theorem snippetExit_step {L : Layout} (P : Prog L) (stk : Stacks L) :
    (compile P.toSnippet).step (snippetExitCfg P stk) =
      some (snippetExitCfg P stk) := by
  simp [Prog.toSnippet, snippetExitCfg, compile, Turing.TM2.step,
    Turing.TM2.stepAux]
  rfl

/-- Iteration from an arbitrary live configuration. -/
def cfgRun {L : Layout} (P : Prog L) (cfg : (compile P).Cfg) (time : Nat) :
    Option (compile P).Cfg :=
  (fun current => current.bind (compile P).step)^[time] (some cfg)

@[simp] theorem cfgRun_zero {L : Layout} (P : Prog L) (cfg : (compile P).Cfg) :
    cfgRun P cfg 0 = some cfg := rfl

theorem cfgRun_succ {L : Layout} (P : Prog L) (cfg : (compile P).Cfg) (time : Nat) :
    cfgRun P cfg (time + 1) = (cfgRun P cfg time).bind (compile P).step := by
  rw [show time + 1 = time.succ by omega]
  exact Function.iterate_succ_apply' _ _ _

theorem cfgRun_toSnippet {L : Layout} (P : Prog L) (time : Nat)
    (cfg out : (compile P).Cfg) (run : cfgRun P cfg time = some out) :
    cfgRun P.toSnippet (embedSnippetCfg P cfg) time =
      some (embedSnippetCfg P out) := by
  induction time generalizing out with
  | zero =>
      have hout : cfg = out := Option.some.inj run
      subst out
      rfl
  | succ time ih =>
      rw [show time + 1 = time.succ by omega, Nat.succ_eq_add_one, cfgRun_succ] at run ⊢
      cases hprefix : cfgRun P cfg time with
      | none => simp [hprefix] at run
      | some middle =>
          have hstep : (compile P).step middle = some out := by simpa [hprefix] using run
          rw [ih middle hprefix]
          exact step_toSnippet P hstep

theorem machineRun_toSnippet {L : Layout} (P : Prog L) (stk : Stacks L)
    (time : Nat) (out : (compile P).Cfg)
    (run : machineRun P stk time = some out) :
    machineRun P.toSnippet stk time = some (embedSnippetCfg P out) := by
  exact cfgRun_toSnippet P time (startCfg P stk) out run

/-- Exact execution to a live exit boundary, with a space bound on the whole
prefix through that boundary. -/
def SnippetExec {L : Layout} (P : Prog L) (initial final : Stacks L)
    (time space : Nat) : Prop :=
  machineRun P.toSnippet initial time = some (snippetExitCfg P final) ∧
    ∀ elapsed cfg, elapsed ≤ time →
      machineRun P.toSnippet initial elapsed = some cfg → total L cfg.stk ≤ space

theorem Exec.toSnippet {L : Layout} {P : Prog L} {initial final : Stacks L}
    {time space : Nat} (execution : Exec P initial final time space) :
    SnippetExec P initial final time space := by
  constructor
  · have run := machineRun_toSnippet P initial time (haltCfg P final) execution.1
    simpa [embedSnippetCfg, haltCfg, snippetExitCfg] using run
  · intro elapsed cfg helapsed run
    cases hsource : machineRun P initial elapsed with
    | none =>
        have hnone := machineRun_none_of_le P initial hsource helapsed
        rw [execution.1] at hnone
        contradiction
    | some sourceCfg =>
        have lifted := machineRun_toSnippet P initial elapsed sourceCfg hsource
        have hcfg : cfg = embedSnippetCfg P sourceCfg :=
          (Option.some.inj (lifted.symm.trans run)).symm
        subst cfg
        simpa using execution.2 elapsed sourceCfg hsource

end RegisterAutomata.PSpace.Machine
