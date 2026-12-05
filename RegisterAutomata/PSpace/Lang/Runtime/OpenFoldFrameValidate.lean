import RegisterAutomata.PSpace.Machine.Frame
import RegisterAutomata.PSpace.Lang.Runtime.OpenFoldFrameStages

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

theorem resetHaltStmt_avoids {L : Layout} {Label Var : Type} (k : L.K)
    (initial : Var) :
    ∀ stmt : TM2.Stmt L.Γ Label Var, StmtAvoids k stmt →
      StmtAvoids k (resetHaltStmt initial stmt)
  | .push key f next, h => ⟨h.1, resetHaltStmt_avoids k initial next h.2⟩
  | .peek key f next, h => ⟨h.1, resetHaltStmt_avoids k initial next h.2⟩
  | .pop key f next, h => ⟨h.1, resetHaltStmt_avoids k initial next h.2⟩
  | .load f next, h => resetHaltStmt_avoids k initial next h
  | .branch f yes no, h =>
      ⟨resetHaltStmt_avoids k initial yes h.1, resetHaltStmt_avoids k initial no h.2⟩
  | .goto f, _ => trivial
  | .halt, _ => trivial

theorem resetHaltProg_avoids {L : Layout} (Q : Prog L) (k : L.K)
    (h : ProgAvoids Q k) : ProgAvoids (resetHaltProg Q) k :=
  fun label => resetHaltStmt_avoids k Q.initial (Q.code label) (h label)

theorem natValidate_avoids_restore {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : ProgAvoids (natValidateProg P) VMKey.restore := by
  apply resetHaltProg_avoids
  intro label
  cases label <;>
    simp [natValueClassifyProg, StmtAvoids]

theorem natValidate_avoids_frames {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : ProgAvoids (natValidateProg P) VMKey.frames := by
  apply resetHaltProg_avoids
  intro label
  cases label <;>
    simp [natValueClassifyProg, StmtAvoids]

theorem openFoldStacks_eq_update {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List V)
    (R : List VTok) (T : List (FrameTok P)) :
    openFoldStacks P input output (encodeValues env) (encodeValues values) R [] [] T =
      Function.update
        (Function.update (vmBoundaryStacks P input output env values [])
          VMKey.restore R) VMKey.frames T := by
  funext key
  cases key <;>
    simp [openFoldStacks, vmBoundaryStacks, vmStacks, Function.update] <;> rfl

/-- Validating a natural-number value on top of `values` works whatever the
restore tape and the frame tape hold. -/
theorem natValidateGen_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (n : Nat) (rest env : List V) (input output : List Bool)
    (R : List VTok) (T : List (FrameTok P)) :
    machineRun (natValidateProg P)
      (openFoldStacks P input output (encodeValues env)
        (encodeValues (.nat n :: rest)) R [] [] T)
      (natValueClassifyTime n) =
    some (haltCfg (natValidateProg P)
      (openFoldStacks P input output (encodeValues env)
        (encodeValues (.nat n :: rest)) R [] [] T)) := by
  rw [openFoldStacks_eq_update]
  exact machineRun_halt_update _ VMKey.frames (natValidate_avoids_frames P) T _ _ _
    (machineRun_halt_update _ VMKey.restore (natValidate_avoids_restore P) R _ _ _
      (natValidate_run P n rest env input output []))

end RegisterAutomata.PSpace.Lang.Runtime
