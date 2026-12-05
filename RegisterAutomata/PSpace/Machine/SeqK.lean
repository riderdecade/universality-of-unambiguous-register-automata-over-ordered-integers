import RegisterAutomata.PSpace.Machine.Cond

/-!
# Sequential composition that keeps the second program's final variable

`P.seqK Q` is `P.seq Q` except that when `Q` halts its local variable is kept
(wrapped in `.inr`) instead of being reset.  This lets a caller read a decision
computed by `Q`, for example a classification used to choose the next PC.
-/

namespace RegisterAutomata.PSpace.Machine

open Turing

variable {L : Layout}

def liftRightKStmt (P Q : Prog L) :
    TM2.Stmt L.Γ Q.Label Q.Var →
      TM2.Stmt L.Γ (P.Label ⊕ Q.Label) (P.Var ⊕ Q.Var)
  | .push k f q =>
      .push k (fun v => f (rightVar P Q v)) (liftRightKStmt P Q q)
  | .peek k f q =>
      .peek k (fun v a => .inr (f (rightVar P Q v) a)) (liftRightKStmt P Q q)
  | .pop k f q =>
      .pop k (fun v a => .inr (f (rightVar P Q v) a)) (liftRightKStmt P Q q)
  | .load f q =>
      .load (fun v => .inr (f (rightVar P Q v))) (liftRightKStmt P Q q)
  | .branch f yes no =>
      .branch (fun v => f (rightVar P Q v))
        (liftRightKStmt P Q yes) (liftRightKStmt P Q no)
  | .goto f => .goto (fun v => .inr (f (rightVar P Q v)))
  | .halt => .halt

def Prog.seqK (P Q : Prog L) : Prog L where
  Label := P.Label ⊕ Q.Label
  Var := P.Var ⊕ Q.Var
  main := .inl P.main
  initial := .inl P.initial
  code
    | .inl l => liftLeftStmt P Q (P.code l)
    | .inr l => liftRightKStmt P Q (Q.code l)

def embedKRightCfg (P Q : Prog L) :
    TM2.Cfg L.Γ Q.Label Q.Var →
      TM2.Cfg L.Γ (P.Label ⊕ Q.Label) (P.Var ⊕ Q.Var)
  | ⟨some l, v, s⟩ => ⟨some (.inr l), .inr v, s⟩
  | ⟨none, v, s⟩ => ⟨none, .inr v, s⟩

private theorem stepAux_liftRightK (P Q : Prog L)
    (q : TM2.Stmt L.Γ Q.Label Q.Var) (v : Q.Var) (s : Stacks L) :
    TM2.stepAux (liftRightKStmt P Q q) (.inr v) s =
      embedKRightCfg P Q (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih =>
      simpa [liftRightKStmt, rightVar, Turing.TM2.stepAux] using
        ih v (Function.update s k (f v :: s k))
  | peek k f q ih =>
      simpa [liftRightKStmt, rightVar, Turing.TM2.stepAux] using ih (f v (s k).head?) s
  | pop k f q ih =>
      simpa [liftRightKStmt, rightVar, Turing.TM2.stepAux] using
        ih (f v (s k).head?) (Function.update s k (s k).tail)
  | load f q ih =>
      simpa [liftRightKStmt, rightVar, Turing.TM2.stepAux] using ih (f v) s
  | branch f yes no ihYes ihNo =>
      cases h : f v <;>
        simp [liftRightKStmt, rightVar, Turing.TM2.stepAux, h, ihYes, ihNo]
  | goto f => rfl
  | halt => rfl

theorem step_embedKLeft (P Q : Prog L)
    {c c' : (compile P).Cfg} (h : (compile P).step c = some c') :
    (compile (P.seqK Q)).step (embedLeftCfg P Q c) =
      some (embedLeftCfg P Q c') := by
  rcases c with ⟨l, v, s⟩
  cases l with
  | none => simp [Turing.TM2.step] at h
  | some l =>
      simp only [compile_step, Turing.TM2.step, Prog.seqK, embedLeftCfg] at h ⊢
      have hc := Option.some.inj h
      subst c'
      exact congrArg some (stepAux_liftLeft P Q (P.code l) v s)

theorem step_embedKRight (P Q : Prog L)
    {c c' : (compile Q).Cfg} (h : (compile Q).step c = some c') :
    (compile (P.seqK Q)).step (embedKRightCfg P Q c) =
      some (embedKRightCfg P Q c') := by
  rcases c with ⟨l, v, s⟩
  cases l with
  | none => simp [Turing.TM2.step] at h
  | some l =>
      simp only [compile_step, Turing.TM2.step, Prog.seqK, embedKRightCfg] at h ⊢
      have hc := Option.some.inj h
      subst c'
      exact congrArg some (stepAux_liftRightK P Q (Q.code l) v s)

/-- Run `P` to its halt, then `Q` to a halted configuration `c`; the combined
program halts with `Q`'s final variable kept. -/
theorem machineRun_seqK (P Q : Prog L) (s0 s1 : Stacks L) {tP tQ : ℕ}
    (c : (compile Q).Cfg) (hc : c.l = none)
    (hP : machineRun P s0 tP = some (haltCfg P s1))
    (hQ : machineRun Q s1 tQ = some c) :
    machineRun (P.seqK Q) s0 (tP + tQ) =
      some { l := none, var := .inr c.var, stk := c.stk } := by
  rw [show tP + tQ = tQ + tP by omega, machineRun, Function.iterate_add_apply]
  have hleft : (fun o => o.bind (compile (P.seqK Q)).step)^[tP]
      (some (startCfg (P.seqK Q) s0)) = some (embedLeftCfg P Q (haltCfg P s1)) :=
    iterate_lift (compile P).step (compile (P.seqK Q)).step (embedLeftCfg P Q)
      (fun _ _ h => step_embedKLeft P Q h) tP (startCfg P s0) (haltCfg P s1) hP
  rw [hleft]
  have hb : embedLeftCfg P Q (haltCfg P s1) = embedKRightCfg P Q (startCfg Q s1) :=
    rfl
  refine (congrArg (fun x => (fun o => o.bind (compile (P.seqK Q)).step)^[tQ]
    (some x)) hb).trans ?_
  have hrun := iterate_lift (compile Q).step (compile (P.seqK Q)).step
    (embedKRightCfg P Q) (fun _ _ h => step_embedKRight P Q h) tQ (startCfg Q s1)
    c hQ
  refine hrun.trans ?_
  rcases c with ⟨l, v, s⟩
  simp only at hc
  subst hc
  rfl

end RegisterAutomata.PSpace.Machine
