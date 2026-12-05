import RegisterAutomata.PSpace.Machine.Exec

namespace RegisterAutomata.PSpace.Machine

open Turing

def leftVar {L : Layout} (P Q : Prog L) : P.Var ⊕ Q.Var → P.Var
  | .inl v => v
  | .inr _ => P.initial

def rightVar {L : Layout} (P Q : Prog L) : P.Var ⊕ Q.Var → Q.Var
  | .inl _ => Q.initial
  | .inr v => v

def liftLeftStmt {L : Layout} (P Q : Prog L) :
    TM2.Stmt L.Γ P.Label P.Var →
      TM2.Stmt L.Γ (P.Label ⊕ Q.Label) (P.Var ⊕ Q.Var)
  | .push k f q =>
      .push k (fun v => f (leftVar P Q v)) (liftLeftStmt P Q q)
  | .peek k f q =>
      .peek k (fun v a => .inl (f (leftVar P Q v) a)) (liftLeftStmt P Q q)
  | .pop k f q =>
      .pop k (fun v a => .inl (f (leftVar P Q v) a)) (liftLeftStmt P Q q)
  | .load f q =>
      .load (fun v => .inl (f (leftVar P Q v))) (liftLeftStmt P Q q)
  | .branch f yes no =>
      .branch (fun v => f (leftVar P Q v))
        (liftLeftStmt P Q yes) (liftLeftStmt P Q no)
  | .goto f => .goto (fun v => .inl (f (leftVar P Q v)))
  | .halt =>
      .load (fun _ => .inr Q.initial) (.goto fun _ => .inr Q.main)

def liftRightStmt {L : Layout} (P Q : Prog L) :
    TM2.Stmt L.Γ Q.Label Q.Var →
      TM2.Stmt L.Γ (P.Label ⊕ Q.Label) (P.Var ⊕ Q.Var)
  | .push k f q =>
      .push k (fun v => f (rightVar P Q v)) (liftRightStmt P Q q)
  | .peek k f q =>
      .peek k (fun v a => .inr (f (rightVar P Q v) a)) (liftRightStmt P Q q)
  | .pop k f q =>
      .pop k (fun v a => .inr (f (rightVar P Q v) a)) (liftRightStmt P Q q)
  | .load f q =>
      .load (fun v => .inr (f (rightVar P Q v))) (liftRightStmt P Q q)
  | .branch f yes no =>
      .branch (fun v => f (rightVar P Q v))
        (liftRightStmt P Q yes) (liftRightStmt P Q no)
  | .goto f => .goto (fun v => .inr (f (rightVar P Q v)))
  | .halt => .load (fun _ => .inl P.initial) .halt

def Prog.seq {L : Layout} (P Q : Prog L) : Prog L where
  Label := P.Label ⊕ Q.Label
  Var := P.Var ⊕ Q.Var
  main := .inl P.main
  initial := .inl P.initial
  code
    | .inl l => liftLeftStmt P Q (P.code l)
    | .inr l => liftRightStmt P Q (Q.code l)

def embedLeftCfg {L : Layout} (P Q : Prog L) :
    TM2.Cfg L.Γ P.Label P.Var →
      TM2.Cfg L.Γ (P.Label ⊕ Q.Label) (P.Var ⊕ Q.Var)
  | ⟨some l, v, s⟩ => ⟨some (.inl l), .inl v, s⟩
  | ⟨none, _, s⟩ => ⟨some (.inr Q.main), .inr Q.initial, s⟩

def embedRightCfg {L : Layout} (P Q : Prog L) :
    TM2.Cfg L.Γ Q.Label Q.Var →
      TM2.Cfg L.Γ (P.Label ⊕ Q.Label) (P.Var ⊕ Q.Var)
  | ⟨some l, v, s⟩ => ⟨some (.inr l), .inr v, s⟩
  | ⟨none, _, s⟩ => ⟨none, .inl P.initial, s⟩

@[simp] theorem embedLeftCfg_stk {L : Layout} (P Q : Prog L)
    (c : (compile P).Cfg) : (embedLeftCfg P Q c).stk = c.stk := by
  cases c with
  | mk l v s => cases l <;> rfl

@[simp] theorem embedRightCfg_stk {L : Layout} (P Q : Prog L)
    (c : (compile Q).Cfg) : (embedRightCfg P Q c).stk = c.stk := by
  cases c with
  | mk l v s => cases l <;> rfl

theorem stepAux_liftLeft {L : Layout} (P Q : Prog L)
    (q : TM2.Stmt L.Γ P.Label P.Var) (v : P.Var) (s : Stacks L) :
    TM2.stepAux (liftLeftStmt P Q q) (.inl v) s =
      embedLeftCfg P Q (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih =>
      simpa [liftLeftStmt, leftVar, Turing.TM2.stepAux] using
        ih v (Function.update s k (f v :: s k))
  | peek k f q ih =>
      simpa [liftLeftStmt, leftVar, Turing.TM2.stepAux] using ih (f v (s k).head?) s
  | pop k f q ih =>
      simpa [liftLeftStmt, leftVar, Turing.TM2.stepAux] using
        ih (f v (s k).head?) (Function.update s k (s k).tail)
  | load f q ih =>
      simpa [liftLeftStmt, leftVar, Turing.TM2.stepAux] using ih (f v) s
  | branch f yes no ihYes ihNo =>
      cases h : f v <;>
        simp [liftLeftStmt, leftVar, Turing.TM2.stepAux, h, ihYes, ihNo]
  | goto f => rfl
  | halt => rfl

private theorem stepAux_liftRight {L : Layout} (P Q : Prog L)
    (q : TM2.Stmt L.Γ Q.Label Q.Var) (v : Q.Var) (s : Stacks L) :
    TM2.stepAux (liftRightStmt P Q q) (.inr v) s =
      embedRightCfg P Q (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih =>
      simpa [liftRightStmt, rightVar, Turing.TM2.stepAux] using
        ih v (Function.update s k (f v :: s k))
  | peek k f q ih =>
      simpa [liftRightStmt, rightVar, Turing.TM2.stepAux] using ih (f v (s k).head?) s
  | pop k f q ih =>
      simpa [liftRightStmt, rightVar, Turing.TM2.stepAux] using
        ih (f v (s k).head?) (Function.update s k (s k).tail)
  | load f q ih =>
      simpa [liftRightStmt, rightVar, Turing.TM2.stepAux] using ih (f v) s
  | branch f yes no ihYes ihNo =>
      cases h : f v <;>
        simp [liftRightStmt, rightVar, Turing.TM2.stepAux, h, ihYes, ihNo]
  | goto f => rfl
  | halt => rfl

theorem step_embedLeft {L : Layout} (P Q : Prog L)
    {c c' : (compile P).Cfg} (h : (compile P).step c = some c') :
    (compile (P.seq Q)).step (embedLeftCfg P Q c) =
      some (embedLeftCfg P Q c') := by
  rcases c with ⟨l, v, s⟩
  cases l with
  | none => simp [Turing.TM2.step] at h
  | some l =>
      simp only [compile_step, Turing.TM2.step, Prog.seq, embedLeftCfg] at h ⊢
      have hc := Option.some.inj h
      subst c'
      exact congrArg some (stepAux_liftLeft P Q (P.code l) v s)

theorem step_embedRight {L : Layout} (P Q : Prog L)
    {c c' : (compile Q).Cfg} (h : (compile Q).step c = some c') :
    (compile (P.seq Q)).step (embedRightCfg P Q c) =
      some (embedRightCfg P Q c') := by
  rcases c with ⟨l, v, s⟩
  cases l with
  | none => simp [Turing.TM2.step] at h
  | some l =>
      simp only [compile_step, Turing.TM2.step, Prog.seq, embedRightCfg] at h ⊢
      have hc := Option.some.inj h
      subst c'
      exact congrArg some (stepAux_liftRight P Q (Q.code l) v s)

private def advance {L : Layout} (P : Prog L) :
    Option (compile P).Cfg → Option (compile P).Cfg :=
  fun c => c.bind (compile P).step

private theorem iterate_advance_none {L : Layout} (P : Prog L) (n : ℕ) :
    (advance P)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, show advance P none = none by rfl, ih]

private theorem iterate_embedLeft {L : Layout} (P Q : Prog L) :
    ∀ n c out, (advance P)^[n] (some c) = some out →
      (advance (P.seq Q))^[n] (some (embedLeftCfg P Q c)) =
        some (embedLeftCfg P Q out)
  | 0, c, out, h => by
      simp only [Function.iterate_zero, id_eq] at h ⊢
      have hc := Option.some.inj h
      subst out
      rfl
  | n + 1, c, out, h => by
      rw [Function.iterate_succ_apply] at h ⊢
      cases hstep : (compile P).step c with
      | none =>
          have hfirst : advance P (some c) = none := by
            change (compile P).step c = none
            exact hstep
          rw [hfirst] at h
          rw [iterate_advance_none] at h
          contradiction
      | some next =>
          have hhead := step_embedLeft P Q hstep
          have hfirst : advance P (some c) = some next := by
            change (compile P).step c = some next
            exact hstep
          rw [hfirst] at h
          rw [show advance (P.seq Q) (some (embedLeftCfg P Q c)) =
              some (embedLeftCfg P Q next) by simpa [advance] using hhead]
          exact iterate_embedLeft P Q n next out h

private theorem iterate_embedRight {L : Layout} (P Q : Prog L) :
    ∀ n c out, (advance Q)^[n] (some c) = some out →
      (advance (P.seq Q))^[n] (some (embedRightCfg P Q c)) =
        some (embedRightCfg P Q out)
  | 0, c, out, h => by
      simp only [Function.iterate_zero, id_eq] at h ⊢
      have hc := Option.some.inj h
      subst out
      rfl
  | n + 1, c, out, h => by
      rw [Function.iterate_succ_apply] at h ⊢
      cases hstep : (compile Q).step c with
      | none =>
          have hfirst : advance Q (some c) = none := by
            change (compile Q).step c = none
            exact hstep
          rw [hfirst] at h
          rw [iterate_advance_none] at h
          contradiction
      | some next =>
          have hhead := step_embedRight P Q hstep
          have hfirst : advance Q (some c) = some next := by
            change (compile Q).step c = some next
            exact hstep
          rw [hfirst] at h
          rw [show advance (P.seq Q) (some (embedRightCfg P Q c)) =
              some (embedRightCfg P Q next) by simpa [advance] using hhead]
          exact iterate_embedRight P Q n next out h

theorem machineRun_seq_left {L : Layout} (P Q : Prog L) (s : Stacks L)
    {n : ℕ} {c : (compile P).Cfg} (h : machineRun P s n = some c) :
    machineRun (P.seq Q) s n = some (embedLeftCfg P Q c) := by
  apply iterate_embedLeft P Q n (startCfg P s) c
  exact h

private theorem machineRun_seq_right {L : Layout} (P Q : Prog L)
    (s₀ s₁ : Stacks L) {tP n : ℕ} {c : (compile Q).Cfg}
    (hP : machineRun P s₀ tP = some (haltCfg P s₁))
    (hQ : machineRun Q s₁ n = some c) :
    machineRun (P.seq Q) s₀ (tP + n) = some (embedRightCfg P Q c) := by
  rw [show tP + n = n + tP by omega, machineRun, Function.iterate_add_apply]
  have hleft := machineRun_seq_left P Q s₀ hP
  change (advance (P.seq Q))^[tP] (some (startCfg (P.seq Q) s₀)) = _ at hleft
  change (advance (P.seq Q))^[n]
    ((advance (P.seq Q))^[tP] (some (startCfg (P.seq Q) s₀))) = _
  rw [hleft]
  have hboundary : embedLeftCfg P Q (haltCfg P s₁) =
      embedRightCfg P Q (startCfg Q s₁) := rfl
  rw [hboundary]
  apply iterate_embedRight P Q n (startCfg Q s₁) c
  exact hQ

theorem machineRun_seq {L : Layout} (P Q : Prog L)
    (s₀ s₁ s₂ : Stacks L) {tP tQ : ℕ}
    (hP : machineRun P s₀ tP = some (haltCfg P s₁))
    (hQ : machineRun Q s₁ tQ = some (haltCfg Q s₂)) :
    machineRun (P.seq Q) s₀ (tP + tQ) =
      some (haltCfg (P.seq Q) s₂) := by
  have h := machineRun_seq_right P Q s₀ s₁ hP hQ
  have hend : embedRightCfg P Q (haltCfg Q s₂) =
      haltCfg (P.seq Q) s₂ := rfl
  rw [hend] at h
  exact h

theorem Exec.seq {L : Layout} {P Q : Prog L}
    {s₀ s₁ s₂ : Stacks L} {tP tQ spP spQ : ℕ}
    (hP : Exec P s₀ s₁ tP spP) (hQ : Exec Q s₁ s₂ tQ spQ) :
    Exec (P.seq Q) s₀ s₂ (tP + tQ) (max spP spQ) := by
  have hrun := machineRun_seq P Q s₀ s₁ s₂ hP.1 hQ.1
  constructor
  · exact hrun
  · intro u c hu
    by_cases hleft : u ≤ tP
    · cases hp : machineRun P s₀ u with
      | none =>
          have hnone := machineRun_none_of_le P s₀ hp hleft
          rw [hP.1] at hnone
          contradiction
      | some cp =>
          have hs := machineRun_seq_left P Q s₀ hp
          rw [hu] at hs
          have hc : c = embedLeftCfg P Q cp := Option.some.inj hs
          subst c
          simpa using (hP.2 u cp hp).trans (Nat.le_max_left _ _)
    · have htPle : tP ≤ u := by omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htPle
      by_cases hright : d ≤ tQ
      · cases hq : machineRun Q s₁ d with
        | none =>
            have hnone := machineRun_none_of_le Q s₁ hq hright
            rw [hQ.1] at hnone
            contradiction
        | some cq =>
            have hs := machineRun_seq_right P Q s₀ s₁ hP.1 hq
            rw [hu] at hs
            have hc : c = embedRightCfg P Q cq := Option.some.inj hs
            subst c
            simpa using (hQ.2 d cq hq).trans (Nat.le_max_right _ _)
      · have hnone0 : machineRun (P.seq Q) s₀ (tP + tQ + 1) = none := by
          rw [machineRun_succ, hrun]
          rfl
        have hd : tQ + 1 ≤ d := by omega
        have htime : tP + tQ + 1 ≤ tP + d := by omega
        have hnone := machineRun_none_of_le (P.seq Q) s₀ hnone0 htime
        rw [hu] at hnone
        contradiction

end RegisterAutomata.PSpace.Machine
