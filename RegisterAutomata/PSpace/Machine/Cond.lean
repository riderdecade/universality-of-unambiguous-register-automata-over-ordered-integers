import RegisterAutomata.PSpace.Machine.Seq

/-!
# Conditional composition

`P.cond sel Q R` runs `P`; when `P` halts it continues with `Q` if `sel` holds of
`P`'s final local variable and with `R` otherwise.  Like `Prog.seq`, the hand-over
happens in the same machine step in which `P` halts.
-/

namespace RegisterAutomata.PSpace.Machine

open Turing

section

variable {L : Layout}

abbrev CLabel (P Q R : Prog L) := P.Label ⊕ (Q.Label ⊕ R.Label)
abbrev CVar (P Q R : Prog L) := P.Var ⊕ (Q.Var ⊕ R.Var)

private def pVar (P Q R : Prog L) : CVar P Q R → P.Var
  | .inl v => v
  | _ => P.initial

private def qVar (P Q R : Prog L) : CVar P Q R → Q.Var
  | .inr (.inl v) => v
  | _ => Q.initial

private def rVar (P Q R : Prog L) : CVar P Q R → R.Var
  | .inr (.inr v) => v
  | _ => R.initial

def condStmtP (P Q R : Prog L) (sel : P.Var → Bool) :
    TM2.Stmt L.Γ P.Label P.Var → TM2.Stmt L.Γ (CLabel P Q R) (CVar P Q R)
  | .push k f q => .push k (fun v => f (pVar P Q R v)) (condStmtP P Q R sel q)
  | .peek k f q =>
      .peek k (fun v a => .inl (f (pVar P Q R v) a)) (condStmtP P Q R sel q)
  | .pop k f q =>
      .pop k (fun v a => .inl (f (pVar P Q R v) a)) (condStmtP P Q R sel q)
  | .load f q => .load (fun v => .inl (f (pVar P Q R v))) (condStmtP P Q R sel q)
  | .branch f yes no =>
      .branch (fun v => f (pVar P Q R v)) (condStmtP P Q R sel yes)
        (condStmtP P Q R sel no)
  | .goto f => .goto (fun v => .inl (f (pVar P Q R v)))
  | .halt =>
      .branch (fun v => sel (pVar P Q R v))
        (.load (fun _ => .inr (.inl Q.initial)) (.goto fun _ => .inr (.inl Q.main)))
        (.load (fun _ => .inr (.inr R.initial)) (.goto fun _ => .inr (.inr R.main)))

def condStmtQ (P Q R : Prog L) :
    TM2.Stmt L.Γ Q.Label Q.Var → TM2.Stmt L.Γ (CLabel P Q R) (CVar P Q R)
  | .push k f q => .push k (fun v => f (qVar P Q R v)) (condStmtQ P Q R q)
  | .peek k f q =>
      .peek k (fun v a => .inr (.inl (f (qVar P Q R v) a))) (condStmtQ P Q R q)
  | .pop k f q =>
      .pop k (fun v a => .inr (.inl (f (qVar P Q R v) a))) (condStmtQ P Q R q)
  | .load f q => .load (fun v => .inr (.inl (f (qVar P Q R v)))) (condStmtQ P Q R q)
  | .branch f yes no =>
      .branch (fun v => f (qVar P Q R v)) (condStmtQ P Q R yes) (condStmtQ P Q R no)
  | .goto f => .goto (fun v => .inr (.inl (f (qVar P Q R v))))
  | .halt => .load (fun _ => .inr (.inl Q.initial)) .halt

def condStmtR (P Q R : Prog L) :
    TM2.Stmt L.Γ R.Label R.Var → TM2.Stmt L.Γ (CLabel P Q R) (CVar P Q R)
  | .push k f q => .push k (fun v => f (rVar P Q R v)) (condStmtR P Q R q)
  | .peek k f q =>
      .peek k (fun v a => .inr (.inr (f (rVar P Q R v) a))) (condStmtR P Q R q)
  | .pop k f q =>
      .pop k (fun v a => .inr (.inr (f (rVar P Q R v) a))) (condStmtR P Q R q)
  | .load f q => .load (fun v => .inr (.inr (f (rVar P Q R v)))) (condStmtR P Q R q)
  | .branch f yes no =>
      .branch (fun v => f (rVar P Q R v)) (condStmtR P Q R yes) (condStmtR P Q R no)
  | .goto f => .goto (fun v => .inr (.inr (f (rVar P Q R v))))
  | .halt => .load (fun _ => .inr (.inr R.initial)) .halt

def Prog.cond (P : Prog L) (sel : P.Var → Bool) (Q R : Prog L) : Prog L where
  Label := CLabel P Q R
  Var := CVar P Q R
  main := .inl P.main
  initial := .inl P.initial
  code
    | .inl l => condStmtP P Q R sel (P.code l)
    | .inr (.inl l) => condStmtQ P Q R (Q.code l)
    | .inr (.inr l) => condStmtR P Q R (R.code l)

def embedCP (P : Prog L) (sel : P.Var → Bool) (Q R : Prog L) :
    TM2.Cfg L.Γ P.Label P.Var → TM2.Cfg L.Γ (CLabel P Q R) (CVar P Q R)
  | ⟨some l, v, s⟩ => ⟨some (.inl l), .inl v, s⟩
  | ⟨none, v, s⟩ =>
      if sel v then ⟨some (.inr (.inl Q.main)), .inr (.inl Q.initial), s⟩
      else ⟨some (.inr (.inr R.main)), .inr (.inr R.initial), s⟩

def embedCQ (P Q R : Prog L) :
    TM2.Cfg L.Γ Q.Label Q.Var → TM2.Cfg L.Γ (CLabel P Q R) (CVar P Q R)
  | ⟨some l, v, s⟩ => ⟨some (.inr (.inl l)), .inr (.inl v), s⟩
  | ⟨none, _, s⟩ => ⟨none, .inr (.inl Q.initial), s⟩

def embedCR (P Q R : Prog L) :
    TM2.Cfg L.Γ R.Label R.Var → TM2.Cfg L.Γ (CLabel P Q R) (CVar P Q R)
  | ⟨some l, v, s⟩ => ⟨some (.inr (.inr l)), .inr (.inr v), s⟩
  | ⟨none, _, s⟩ => ⟨none, .inr (.inr R.initial), s⟩

private theorem stepAux_condP (P Q R : Prog L) (sel : P.Var → Bool)
    (q : TM2.Stmt L.Γ P.Label P.Var) (v : P.Var) (s : Stacks L) :
    TM2.stepAux (condStmtP P Q R sel q) (.inl v) s =
      embedCP P sel Q R (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih =>
      simpa [condStmtP, pVar, Turing.TM2.stepAux] using
        ih v (Function.update s k (f v :: s k))
  | peek k f q ih =>
      simpa [condStmtP, pVar, Turing.TM2.stepAux] using ih (f v (s k).head?) s
  | pop k f q ih =>
      simpa [condStmtP, pVar, Turing.TM2.stepAux] using
        ih (f v (s k).head?) (Function.update s k (s k).tail)
  | load f q ih =>
      simpa [condStmtP, pVar, Turing.TM2.stepAux] using ih (f v) s
  | branch f yes no ihYes ihNo =>
      cases h : f v <;>
        simp [condStmtP, pVar, Turing.TM2.stepAux, h, ihYes, ihNo]
  | goto f => rfl
  | halt =>
      cases h : sel v <;> simp [condStmtP, pVar, Turing.TM2.stepAux, embedCP, h]

private theorem stepAux_condQ (P Q R : Prog L)
    (q : TM2.Stmt L.Γ Q.Label Q.Var) (v : Q.Var) (s : Stacks L) :
    TM2.stepAux (condStmtQ P Q R q) (.inr (.inl v)) s =
      embedCQ P Q R (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih =>
      simpa [condStmtQ, qVar, Turing.TM2.stepAux] using
        ih v (Function.update s k (f v :: s k))
  | peek k f q ih =>
      simpa [condStmtQ, qVar, Turing.TM2.stepAux] using ih (f v (s k).head?) s
  | pop k f q ih =>
      simpa [condStmtQ, qVar, Turing.TM2.stepAux] using
        ih (f v (s k).head?) (Function.update s k (s k).tail)
  | load f q ih =>
      simpa [condStmtQ, qVar, Turing.TM2.stepAux] using ih (f v) s
  | branch f yes no ihYes ihNo =>
      cases h : f v <;>
        simp [condStmtQ, qVar, Turing.TM2.stepAux, h, ihYes, ihNo]
  | goto f => rfl
  | halt => rfl

private theorem stepAux_condR (P Q R : Prog L)
    (q : TM2.Stmt L.Γ R.Label R.Var) (v : R.Var) (s : Stacks L) :
    TM2.stepAux (condStmtR P Q R q) (.inr (.inr v)) s =
      embedCR P Q R (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih =>
      simpa [condStmtR, rVar, Turing.TM2.stepAux] using
        ih v (Function.update s k (f v :: s k))
  | peek k f q ih =>
      simpa [condStmtR, rVar, Turing.TM2.stepAux] using ih (f v (s k).head?) s
  | pop k f q ih =>
      simpa [condStmtR, rVar, Turing.TM2.stepAux] using
        ih (f v (s k).head?) (Function.update s k (s k).tail)
  | load f q ih =>
      simpa [condStmtR, rVar, Turing.TM2.stepAux] using ih (f v) s
  | branch f yes no ihYes ihNo =>
      cases h : f v <;>
        simp [condStmtR, rVar, Turing.TM2.stepAux, h, ihYes, ihNo]
  | goto f => rfl
  | halt => rfl

theorem step_embedCP (P : Prog L) (sel : P.Var → Bool) (Q R : Prog L)
    {c c' : (compile P).Cfg} (h : (compile P).step c = some c') :
    (compile (P.cond sel Q R)).step (embedCP P sel Q R c) =
      some (embedCP P sel Q R c') := by
  rcases c with ⟨l, v, s⟩
  cases l with
  | none => simp [Turing.TM2.step] at h
  | some l =>
      simp only [compile_step, Turing.TM2.step, Prog.cond, embedCP] at h ⊢
      have hc := Option.some.inj h
      subst c'
      exact congrArg some (stepAux_condP P Q R sel (P.code l) v s)

theorem step_embedCQ (P Q R : Prog L) (sel : P.Var → Bool)
    {c c' : (compile Q).Cfg} (h : (compile Q).step c = some c') :
    (compile (P.cond sel Q R)).step (embedCQ P Q R c) =
      some (embedCQ P Q R c') := by
  rcases c with ⟨l, v, s⟩
  cases l with
  | none => simp [Turing.TM2.step] at h
  | some l =>
      simp only [compile_step, Turing.TM2.step, Prog.cond, embedCQ] at h ⊢
      have hc := Option.some.inj h
      subst c'
      exact congrArg some (stepAux_condQ P Q R (Q.code l) v s)

theorem step_embedCR (P Q R : Prog L) (sel : P.Var → Bool)
    {c c' : (compile R).Cfg} (h : (compile R).step c = some c') :
    (compile (P.cond sel Q R)).step (embedCR P Q R c) =
      some (embedCR P Q R c') := by
  rcases c with ⟨l, v, s⟩
  cases l with
  | none => simp [Turing.TM2.step] at h
  | some l =>
      simp only [compile_step, Turing.TM2.step, Prog.cond, embedCR] at h ⊢
      have hc := Option.some.inj h
      subst c'
      exact congrArg some (stepAux_condR P Q R (R.code l) v s)

/-- A step-preserving map between configuration spaces preserves whole runs. -/
theorem iterate_lift {A B : Type} (fa : A → Option A) (fb : B → Option B)
    (emb : A → B) (hstep : ∀ c c', fa c = some c' → fb (emb c) = some (emb c')) :
    ∀ n c out, (fun o => o.bind fa)^[n] (some c) = some out →
      (fun o => o.bind fb)^[n] (some (emb c)) = some (emb out)
  | 0, c, out, h => by
      simp only [Function.iterate_zero, id_eq] at h ⊢
      have hc := Option.some.inj h
      subst out
      rfl
  | n + 1, c, out, h => by
      rw [Function.iterate_succ_apply] at h ⊢
      cases hstep' : fa c with
      | none =>
          rw [Option.bind_some, hstep'] at h
          have hnone : ∀ m : ℕ, (fun o : Option A => o.bind fa)^[m] none = none := by
            intro m
            induction m with
            | zero => rfl
            | succ m ih => rw [Function.iterate_succ_apply]; exact ih
          rw [hnone] at h
          contradiction
      | some next =>
          rw [Option.bind_some, hstep'] at h
          rw [Option.bind_some, hstep c next hstep']
          exact iterate_lift fa fb emb hstep n next out h

theorem machineRun_cond_pos (P : Prog L) (sel : P.Var → Bool) (Q R : Prog L)
    (s s2 : Stacks L) {tP tQ : ℕ} (c : (compile P).Cfg)
    (hc : c.l = none) (hP : machineRun P s tP = some c) (hsel : sel c.var = true)
    (hQ : machineRun Q c.stk tQ = some (haltCfg Q s2)) :
    machineRun (P.cond sel Q R) s (tP + tQ) =
      some { l := none, var := .inr (.inl Q.initial), stk := s2 } := by
  rw [show tP + tQ = tQ + tP by omega, machineRun, Function.iterate_add_apply]
  have hleft : (fun o => o.bind (compile (P.cond sel Q R)).step)^[tP]
      (some (startCfg (P.cond sel Q R) s)) = some (embedCP P sel Q R c) :=
    iterate_lift (compile P).step (compile (P.cond sel Q R)).step
      (embedCP P sel Q R) (fun _ _ h => step_embedCP P sel Q R h) tP
      (startCfg P s) c hP
  rw [hleft]
  rcases c with ⟨l, v, cs⟩
  simp only at hc hsel hQ
  subst hc
  have hb : embedCP P sel Q R ⟨none, v, cs⟩ = embedCQ P Q R (startCfg Q cs) := by
    simp [embedCP, hsel, embedCQ, startCfg]
  refine (congrArg (fun x => (fun o => o.bind (compile (P.cond sel Q R)).step)^[tQ]
    (some x)) hb).trans ?_
  exact iterate_lift (compile Q).step (compile (P.cond sel Q R)).step
    (embedCQ P Q R) (fun _ _ h => step_embedCQ P Q R sel h) tQ (startCfg Q cs)
    (haltCfg Q s2) hQ

theorem machineRun_cond_neg (P : Prog L) (sel : P.Var → Bool) (Q R : Prog L)
    (s s2 : Stacks L) {tP tR : ℕ} (c : (compile P).Cfg)
    (hc : c.l = none) (hP : machineRun P s tP = some c) (hsel : sel c.var = false)
    (hR : machineRun R c.stk tR = some (haltCfg R s2)) :
    machineRun (P.cond sel Q R) s (tP + tR) =
      some { l := none, var := .inr (.inr R.initial), stk := s2 } := by
  rw [show tP + tR = tR + tP by omega, machineRun, Function.iterate_add_apply]
  have hleft : (fun o => o.bind (compile (P.cond sel Q R)).step)^[tP]
      (some (startCfg (P.cond sel Q R) s)) = some (embedCP P sel Q R c) :=
    iterate_lift (compile P).step (compile (P.cond sel Q R)).step
      (embedCP P sel Q R) (fun _ _ h => step_embedCP P sel Q R h) tP
      (startCfg P s) c hP
  rw [hleft]
  rcases c with ⟨l, v, cs⟩
  simp only at hc hsel hR
  subst hc
  have hb : embedCP P sel Q R ⟨none, v, cs⟩ = embedCR P Q R (startCfg R cs) := by
    simp [embedCP, hsel, embedCR, startCfg]
  refine (congrArg (fun x => (fun o => o.bind (compile (P.cond sel Q R)).step)^[tR]
    (some x)) hb).trans ?_
  exact iterate_lift (compile R).step (compile (P.cond sel Q R)).step
    (embedCR P Q R) (fun _ _ h => step_embedCR P Q R sel h) tR (startCfg R cs)
    (haltCfg R s2) hR

end

end RegisterAutomata.PSpace.Machine
