import RegisterAutomata.PSpace.Machine.Frame
import RegisterAutomata.PSpace.Lang.Runtime.FoldNextOne

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

theorem liftDataKey_injective : Function.Injective liftDataKey := by
  intro a b h
  cases a <;> cases b <;> simp [liftDataKey] at h ⊢

/-- Lifting a data-layout statement to the VM layout preserves which stacks it
avoids. -/
theorem liftDataStmt_avoids {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) {Label Var : Type} (k : DataKey) :
    ∀ stmt : TM2.Stmt dataLayout.Γ Label Var,
      StmtAvoids (L := dataLayout) k stmt →
      StmtAvoids (L := vmLayout P) (liftDataKey k) (liftDataStmt P stmt) := by
  intro stmt
  induction stmt with
  | push key value next ih =>
      intro h
      cases key <;>
        simp only [liftDataStmt, StmtAvoids] <;>
        exact ⟨fun hk => h.1 (liftDataKey_injective hk), ih h.2⟩
  | peek key update next ih =>
      intro h
      cases key <;>
        simp only [liftDataStmt, StmtAvoids] <;>
        exact ⟨fun hk => h.1 (liftDataKey_injective hk), ih h.2⟩
  | pop key update next ih =>
      intro h
      cases key <;>
        simp only [liftDataStmt, StmtAvoids] <;>
        exact ⟨fun hk => h.1 (liftDataKey_injective hk), ih h.2⟩
  | load update next ih =>
      intro h
      exact ih h
  | branch test yes no ihYes ihNo =>
      intro h
      exact ⟨ihYes h.1, ihNo h.2⟩
  | goto next => intro _; trivial
  | halt => intro _; trivial

theorem liftDataProg_avoids {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (Q : Prog dataLayout) (k : DataKey)
    (h : ProgAvoids Q k) :
    ProgAvoids (liftDataProg P Q) (liftDataKey k) :=
  fun label => liftDataStmt_avoids P k (Q.code label) (h label)

theorem dropTopValue_avoids_copy : ProgAvoids dropTopValueProg DataKey.copy := by
  intro label
  cases label <;> simp [dropTopValueProg, StmtAvoids]

theorem moveValueToEnvData_avoids_copy :
    ProgAvoids moveValueToEnvDataProg DataKey.copy := by
  intro label
  cases label <;> simp [moveValueToEnvDataProg, StmtAvoids]

/-- Dropping the top value works whatever the copy tape holds. -/
theorem dropTopValueVM_run_copy {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (value : V) (tail env : List V) (input output : List Bool)
    (frames : List (Frame P)) (C : List VTok) :
    machineRun (dropTopValueVMProg P)
      (Function.update
        (vmBoundaryStacks P input output env (value :: tail) frames)
        VMKey.copy C)
      (encodeV value).length =
    some (haltCfg (dropTopValueVMProg P)
      (Function.update (vmBoundaryStacks P input output env tail frames)
        VMKey.copy C)) :=
  machineRun_halt_update _ VMKey.copy
    (liftDataProg_avoids P _ DataKey.copy dropTopValue_avoids_copy) C _ _ _
    (dropTopValueVM_run P value tail env input output frames)

/-- Moving the top value onto `env` works whatever the copy tape holds. -/
theorem moveValueToEnvProg_run_copy {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (value : V) (tail env : List V) (input output : List Bool)
    (frames : List (Frame P)) (C : List VTok) :
    machineRun (moveValueToEnvProg P)
      (Function.update
        (vmBoundaryStacks P input output env (value :: tail) frames)
        VMKey.copy C)
      (2 * (encodeV value).length + 1) =
    some (haltCfg (moveValueToEnvProg P)
      (Function.update
        (vmBoundaryStacks P input output (value :: env) tail frames)
        VMKey.copy C)) :=
  machineRun_halt_update _ VMKey.copy
    (liftDataProg_avoids P _ DataKey.copy moveValueToEnvData_avoids_copy) C _ _ _
    (moveValueToEnvProg_run P value tail env input output frames)

end RegisterAutomata.PSpace.Lang.Runtime
