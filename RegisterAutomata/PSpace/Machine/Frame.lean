import RegisterAutomata.PSpace.Machine.Exec

/-!
# Frame rule for stack programs

If a program never pushes to, peeks at or pops stack `k`, then replacing the
contents of `k` replaces it in every configuration of the run, at every time.
This lets results proved for stacks in a canonical state apply when the unused
stacks hold arbitrary data.
-/

namespace RegisterAutomata.PSpace.Machine

open Turing

/-- The statement never pushes, peeks or pops stack `k`. -/
def StmtAvoids {L : Layout} {Label Var : Type} (k : L.K) :
    TM2.Stmt L.Γ Label Var → Prop
  | .push key _ next => key ≠ k ∧ StmtAvoids k next
  | .peek key _ next => key ≠ k ∧ StmtAvoids k next
  | .pop key _ next => key ≠ k ∧ StmtAvoids k next
  | .load _ next => StmtAvoids k next
  | .branch _ yes no => StmtAvoids k yes ∧ StmtAvoids k no
  | .goto _ => True
  | .halt => True

/-- Every statement of the program avoids stack `k`. -/
def ProgAvoids {L : Layout} (Q : Prog L) (k : L.K) : Prop :=
  ∀ label, StmtAvoids k (Q.code label)

theorem stepAux_update {L : Layout} {Label Var : Type} (k : L.K)
    (s : List (L.Γ k)) :
    ∀ (stmt : TM2.Stmt L.Γ Label Var), StmtAvoids k stmt →
      ∀ (var : Var) (stk : Stacks L),
      TM2.stepAux stmt var (Function.update stk k s) =
        { l := (TM2.stepAux stmt var stk).l
          var := (TM2.stepAux stmt var stk).var
          stk := Function.update (TM2.stepAux stmt var stk).stk k s }
  | .push key f next, h, var, stk => by
      simp only [TM2.stepAux]
      rw [Function.update_of_ne h.1, Function.update_comm h.1.symm]
      exact stepAux_update k s next h.2 var _
  | .peek key f next, h, var, stk => by
      simp only [TM2.stepAux]
      rw [Function.update_of_ne h.1]
      exact stepAux_update k s next h.2 _ stk
  | .pop key f next, h, var, stk => by
      simp only [TM2.stepAux]
      rw [Function.update_of_ne h.1, Function.update_comm h.1.symm]
      exact stepAux_update k s next h.2 _ _
  | .load f next, h, var, stk => by
      simp only [TM2.stepAux]
      exact stepAux_update k s next h (f var) stk
  | .branch f yes no, h, var, stk => by
      simp only [TM2.stepAux]
      cases f var
      · exact stepAux_update k s no h.2 var stk
      · exact stepAux_update k s yes h.1 var stk
  | .goto f, _, var, stk => by
      simp [TM2.stepAux]
  | .halt, _, var, stk => by
      simp [TM2.stepAux]

/-- Replace the contents of stack `k` in a configuration. -/
def withStack {L : Layout} {Q : Prog L} (c : (compile Q).Cfg) (k : L.K)
    (s : List (L.Γ k)) : (compile Q).Cfg :=
  { l := c.l, var := c.var, stk := Function.update c.stk k s }

theorem step_withStack {L : Layout} (Q : Prog L) (k : L.K) (hQ : ProgAvoids Q k)
    (c : (compile Q).Cfg) (s : List (L.Γ k)) :
    (compile Q).step (withStack c k s) =
      ((compile Q).step c).map fun d => withStack d k s := by
  rcases c with ⟨label, var, stk⟩
  cases label with
  | none =>
      simp only [withStack, compile_step, TM2.step]
      rfl
  | some label =>
      have h := stepAux_update (Label := Q.Label) (Var := Q.Var) k s
        (Q.code label) (hQ label) var stk
      simp only [withStack, compile_step, TM2.step]
      exact congrArg some h

theorem machineRun_withStack {L : Layout} (Q : Prog L) (k : L.K)
    (hQ : ProgAvoids Q k) (s : List (L.Γ k)) (stk : Stacks L) (t : ℕ)
    (c : (compile Q).Cfg) (h : machineRun Q stk t = some c) :
    machineRun Q (Function.update stk k s) t = some (withStack c k s) := by
  induction t generalizing c with
  | zero =>
      simp only [machineRun_zero, Option.some.injEq] at h
      subst h
      rfl
  | succ t ih =>
      rw [machineRun_succ] at h ⊢
      cases hprev : machineRun Q stk t with
      | none => simp [hprev] at h
      | some prev =>
          rw [hprev] at h
          rw [ih prev hprev]
          simp only [Option.bind_some] at h ⊢
          rw [step_withStack Q k hQ prev s, h]
          rfl

/-- A halting run keeps halting after any replacement of an avoided stack. -/
theorem machineRun_halt_update {L : Layout} (Q : Prog L) (k : L.K)
    (hQ : ProgAvoids Q k) (s : List (L.Γ k)) (stk stk' : Stacks L) (t : ℕ)
    (h : machineRun Q stk t = some (haltCfg Q stk')) :
    machineRun Q (Function.update stk k s) t =
      some (haltCfg Q (Function.update stk' k s)) :=
  machineRun_withStack Q k hQ s stk t _ h

end RegisterAutomata.PSpace.Machine
