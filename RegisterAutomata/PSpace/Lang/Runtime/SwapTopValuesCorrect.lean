import RegisterAutomata.PSpace.Lang.Runtime.SwapTopValues
import RegisterAutomata.PSpace.Machine.StmtSpace

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

def swapTopTwoValuesProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  liftDataProg P swapTopTwoValuesDataProg

private theorem swap_embed_boundary {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List V)
    (frames : List (Frame P)) :
    embedDataStacks P (dataStacks input output env values [] [] 0)
        (encodeFrames P frames) =
      vmBoundaryStacks P input output env values frames := by
  funext key
  cases key <;>
    simp [embedDataStacks, dataStacks, vmBoundaryStacks, vmStacks, encodeValues]
  all_goals rfl

theorem swapTopTwoValues_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (a b : V) (rest env : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (swapTopTwoValuesProg P)
      (vmBoundaryStacks P input output env (a :: b :: rest) frames)
      (swapTopTwoValuesTime a b) =
    some (haltCfg (swapTopTwoValuesProg P)
      (vmBoundaryStacks P input output env (b :: a :: rest) frames)) := by
  rw [← swap_embed_boundary P input output env (a :: b :: rest) frames,
    ← swap_embed_boundary P input output env (b :: a :: rest) frames]
  rw [swapTopTwoValuesProg, machineRun_liftDataProg,
    swapTopTwoValuesDataProg_run]
  rfl

theorem swapTopTwoValues_after_halt {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (a b : V) (rest env : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (swapTopTwoValuesProg P)
      (vmBoundaryStacks P input output env (a :: b :: rest) frames)
      (swapTopTwoValuesTime a b + 1) = none := by
  rw [machineRun_succ, swapTopTwoValues_run]
  rfl

theorem swapTopTwoValues_exec {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (a b : V) (rest env : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    Exec (swapTopTwoValuesProg P)
      (vmBoundaryStacks P input output env (a :: b :: rest) frames)
      (vmBoundaryStacks P input output env (b :: a :: rest) frames)
      (swapTopTwoValuesTime a b)
      (total (vmLayout P)
          (vmBoundaryStacks P input output env (a :: b :: rest) frames) +
        swapTopTwoValuesTime a b * (swapTopTwoValuesProg P).pushBound) := by
  apply exec_of_exact_run_pushBound
  exact swapTopTwoValues_run P a b rest env input output frames

abbrev SwapTopValuesCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) := (compile (swapTopTwoValuesProg P)).Cfg

def swapTopTwoValuesCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (label : Option SwapTopValuesLabel) (var : SwapTopValuesVar)
    (input output : List Bool) (env values restore copy : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) : SwapTopValuesCfg P where
  l := label
  var := var
  stk := embedDataStacks P
    (swapTopTwoValuesStacks input output env values restore copy depth) frames

def swapTopTwoValuesRunFrom {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (cfg : SwapTopValuesCfg P) (time : Nat) :
    Option (SwapTopValuesCfg P) :=
  (fun current => current.bind (compile (swapTopTwoValuesProg P)).step)^[time]
    (some cfg)

end RegisterAutomata.PSpace.Lang.Runtime
