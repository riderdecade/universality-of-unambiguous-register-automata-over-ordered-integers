import RegisterAutomata.PSpace.Lang.Runtime.FoldFrameBuild

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

/-! Single-token micro-operations on the value, copy and restore tapes. Each is
one machine step. -/

private def tokVar : Option VTok → VTok := fun t => t.getD .close

/-- Move the top token of `values` onto `copy`. -/
def valuesToCopyTokProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := Unit
  Var := Option VTok
  main := ()
  initial := none
  code _ := .pop .values (fun _ t => t) (.push .copy tokVar (.load (fun _ => none) .halt))

/-- Move the top token of `copy` onto `values`. -/
def copyToValuesTokProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := Unit
  Var := Option VTok
  main := ()
  initial := none
  code _ := .pop .copy (fun _ t => t) (.push .values tokVar (.load (fun _ => none) .halt))

/-- Discard the top token of `values`. -/
def dropValuesTokProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := Unit
  Var := Option VTok
  main := ()
  initial := none
  code _ := .pop .values (fun _ t => t) (.load (fun _ => none) .halt)

/-- Push one fixed token onto `values`. -/
def pushValuesTokProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (tok : VTok) : Prog (vmLayout P) where
  Label := Unit
  Var := Option VTok
  main := ()
  initial := none
  code _ := .push .values (fun _ => tok) (.load (fun _ => none) .halt)

theorem valuesToCopyTok_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (tok : VTok) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    machineRun (valuesToCopyTokProg P)
      (openFoldStacks P input output env (tok :: values) restore copy depth frames) 1 =
    some (haltCfg (valuesToCopyTokProg P)
      (openFoldStacks P input output env values restore (tok :: copy) depth frames)) := by
  rw [machineRun_succ, machineRun_zero]
  simp [valuesToCopyTokProg, startCfg, haltCfg, tokVar, compile, TM2.step,
    TM2.stepAux, vmLayout, VMKey.Alphabet, openFoldStacks]
  congr 3
  funext key
  cases key <;> first | rfl | simp [Function.update, openFoldStacks]

theorem copyToValuesTok_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (tok : VTok) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    machineRun (copyToValuesTokProg P)
      (openFoldStacks P input output env values restore (tok :: copy) depth frames) 1 =
    some (haltCfg (copyToValuesTokProg P)
      (openFoldStacks P input output env (tok :: values) restore copy depth frames)) := by
  rw [machineRun_succ, machineRun_zero]
  simp [copyToValuesTokProg, startCfg, haltCfg, tokVar, compile, TM2.step,
    TM2.stepAux, vmLayout, VMKey.Alphabet, openFoldStacks]
  congr 3
  funext key
  cases key <;> first | rfl | simp [Function.update, openFoldStacks]

theorem dropValuesTok_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (tok : VTok) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    machineRun (dropValuesTokProg P)
      (openFoldStacks P input output env (tok :: values) restore copy depth frames) 1 =
    some (haltCfg (dropValuesTokProg P)
      (openFoldStacks P input output env values restore copy depth frames)) := by
  rw [machineRun_succ, machineRun_zero]
  simp [dropValuesTokProg, startCfg, haltCfg, compile, TM2.step, TM2.stepAux,
    vmLayout, VMKey.Alphabet, openFoldStacks]
  congr 3
  funext key
  cases key <;> first | rfl | simp [Function.update, openFoldStacks]

theorem pushValuesTok_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (tok : VTok) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    machineRun (pushValuesTokProg P tok)
      (openFoldStacks P input output env values restore copy depth frames) 1 =
    some (haltCfg (pushValuesTokProg P tok)
      (openFoldStacks P input output env (tok :: values) restore copy depth frames)) := by
  rw [machineRun_succ, machineRun_zero]
  simp [pushValuesTokProg, startCfg, haltCfg, compile, TM2.step, TM2.stepAux,
    vmLayout, VMKey.Alphabet, openFoldStacks]
  congr 3
  funext key
  cases key <;> first | rfl | simp [Function.update, openFoldStacks]

end RegisterAutomata.PSpace.Lang.Runtime
