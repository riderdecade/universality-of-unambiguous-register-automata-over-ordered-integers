import Lean.Replay
import Lean.Elab.Command
import RegisterAutomata

/-!
Replays the main theorems, and everything they depend on, through the Lean
kernel starting from an empty environment. Run with

    lake env lean scripts/KernelReplay.lean
-/

open Lean Elab Command

/-- All constants reachable from `roots`. Fails on unsafe or partial
declarations and on any non-standard axiom. -/
partial def proofClosure (env : Environment) (roots : List Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := roots
  let mut selected : Std.HashMap Name ConstantInfo := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if selected.contains n then continue
    let some ci := env.find? n | throw <| IO.userError s!"MISSING {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"UNSAFE_OR_PARTIAL {n}"
    if ci matches .axiomInfo _ then
      unless n == `propext || n == `Classical.choice || n == `Quot.sound do
        throw <| IO.userError s!"NONSTANDARD_AXIOM {n}"
    selected := selected.insert n ci
    todo := ci.getUsedConstantsAsSet.toList ++ todo
    if let .inductInfo v := ci then
      todo := v.all ++ v.ctors ++ todo
  return selected

def replayRoots (env : Environment) (roots : List Name) : IO Unit := do
  let closure ← proofClosure env roots
  IO.println s!"CLOSURE_CONSTANTS {closure.size}"
  let empty ← mkEmptyEnvironment 0
  unless empty.header.trustLevel == 0 do
    throw <| IO.userError "NONZERO_EMPTY_TRUST"
  unless empty.constants.toList.isEmpty do
    throw <| IO.userError "NONEMPTY_STARTING_ENVIRONMENT"
  let checked ← Lean.Environment.replay closure empty
  for n in roots do
    unless (checked.toKernelEnv.find? n).isSome do
      throw <| IO.userError s!"ROOT_MISSING_AFTER_REPLAY {n}"
  IO.println "KERNEL_REPLAY_SUCCESS"

run_cmd do
  let env ← getEnv
  replayRoots env
    [``RegisterAutomata.PSpace.universality_pspaceComplete,
     ``RegisterAutomata.PSpace.universality_decidable_by_tm,
     ``RegisterAutomata.Atlas.atlas_tcs0136,
     ``RegisterAutomata.WireAutomaton.universality_decidability,
     ``RegisterAutomata.CompactWire.compact_integer_universality_primrec,
     ``RegisterAutomata.BottomWire.bottom_universality_primrec]
