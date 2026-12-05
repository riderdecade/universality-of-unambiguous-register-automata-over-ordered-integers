import RegisterAutomata.PSpace.Lang.Runtime.VMLayoutLift
import RegisterAutomata.PSpace.Lang.Runtime.PushLit

namespace RegisterAutomata.PSpace.Lang.Runtime

open RegisterAutomata.PSpace.Machine

/--
`DataBoundary` relates only the data fields of an abstract VM state to the
canonical finite-stack encoding.  The abstract program counter is deliberately
not represented here; encoding it requires a dispatcher/continuation layer.
-/
def DataBoundary {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (s : State P)
    (encoded : Stacks (vmLayout P)) : Prop :=
  encoded = vmBoundaryStacks P input output s.env s.values s.frames

@[simp] theorem dataBoundary_canonical {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (s : State P) :
    DataBoundary P input output s
      (vmBoundaryStacks P input output s.env s.values s.frames) := rfl

theorem dataBoundary_total {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {input output : List Bool} {s : State P}
    {encoded : Stacks (vmLayout P)}
    (h : DataBoundary P input output s encoded) :
    total (vmLayout P) encoded =
      input.length + output.length + encodedValuesSize s.env +
        encodedValuesSize s.values + encodedFramesSize P s.frames := by
  rw [h]
  exact vmBoundaryStacks_total P input output s.env s.values s.frames

theorem step_pushLit_dataEffect {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) {pc next : PC P} {v : V} {values env : List V}
    {frames : List (Frame P)}
    (hfetch : fetch P pc = .pushLit v) (hadvance : advance pc 1 = some next) :
    step ({ pc := some pc, values := values, env := env, frames := frames } : State P) =
      some { pc := some next, values := v :: values, env := env, frames := frames } := by
  simp [step, hfetch, hadvance]

@[simp] theorem embedDataStacks_boundary {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List V)
    (frames : List (Frame P)) :
    embedDataStacks P (dataStacks input output env values [] [] 0)
        (encodeFrames P frames) =
      vmBoundaryStacks P input output env values frames := by
  funext key
  cases key <;> rfl

theorem vmBoundaryStacks_total_eq_data {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List V)
    (frames : List (Frame P)) :
    total (vmLayout P) (vmBoundaryStacks P input output env values frames) =
      total dataLayout (dataStacks input output env values [] [] 0) +
        encodedFramesSize P frames := by
  rw [vmBoundaryStacks_total, dataStacks_total]
  simp [encodedValuesSize]

theorem lift_pushLitProg_exec {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (v : V) (input output : List Bool) (env values : List V)
    (frames : List (Frame P)) :
    Exec (liftDataProg P (pushLitProg v))
      (vmBoundaryStacks P input output env values frames)
      (vmBoundaryStacks P input output env (v :: values) frames)
      ((encodeV v).length + 1)
      (total (vmLayout P) (vmBoundaryStacks P input output env values frames) +
        (encodeV v).length) := by
  have lifted := liftDataProg_exec P
    (pushLitProg_exec v input output env values) (encodeFrames P frames)
  rw [embedDataStacks_boundary, embedDataStacks_boundary] at lifted
  convert lifted using 1
  rw [vmBoundaryStacks_total_eq_data, encodeFrames_length]
  omega

/--
The literal macro has the same data effect as the abstract `pushLit` branch.
This theorem intentionally does not encode or simulate the concrete PC,
dispatcher, or continuation, so it is not a full refinement of `step`.
-/
theorem pushLit_macro_refines_dataEffect {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) {pc next : PC P} {v : V}
    {values env : List V} {frames : List (Frame P)}
    (hfetch : fetch P pc = .pushLit v) (hadvance : advance pc 1 = some next) :
    step ({ pc := some pc, values := values, env := env, frames := frames } : State P) =
        some { pc := some next, values := v :: values, env := env, frames := frames } ∧
      Exec (liftDataProg P (pushLitProg v))
        (vmBoundaryStacks P input output env values frames)
        (vmBoundaryStacks P input output env (v :: values) frames)
        ((encodeV v).length + 1)
        (total (vmLayout P) (vmBoundaryStacks P input output env values frames) +
          (encodeV v).length) := by
  exact ⟨step_pushLit_dataEffect P hfetch hadvance,
    lift_pushLitProg_exec P v input output env values frames⟩

end RegisterAutomata.PSpace.Lang.Runtime
