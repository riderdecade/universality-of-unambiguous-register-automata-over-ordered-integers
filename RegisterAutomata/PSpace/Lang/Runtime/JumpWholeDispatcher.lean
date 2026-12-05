import RegisterAutomata.PSpace.Machine.Snippet
import RegisterAutomata.PSpace.Lang.Runtime.VMEncoding

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

/-- Resolve a jump instruction at one PC of the fixed source program. -/
def jumpTarget {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) : Option (PC P) :=
  match fetch P pc with
  | .jump offset => advance pc offset
  | _ => none

theorem jumpTarget_advance_none {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) {pc : PC P} {offset : Nat}
    (hfetch : fetch P pc = .jump offset) (hadvance : advance pc offset = none) :
    jumpTarget P pc = none := by
  simp [jumpTarget, hfetch, hadvance]

theorem jumpTarget_nonjump {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) {pc : PC P}
    (hnot : ∀ offset, fetch P pc ≠ .jump offset) :
    jumpTarget P pc = none := by
  unfold jumpTarget
  cases hfetch : fetch P pc <;> simp_all

abbrev JumpWholeLabel {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) :=
  PC P ⊕ Unit

private def jumpDispatchLabel {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (pc : PC P) : JumpWholeLabel P :=
  .inl pc

private def jumpFailLabel {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} : JumpWholeLabel P :=
  .inr ()

/--
A finite, input-independent dispatcher for `jump` instructions only.  Each PC
is compiled to one static `goto`; non-jumps and invalid advances go to `fail`.
-/
def jumpWholeDispatcher {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := JumpWholeLabel P
  Var := Unit
  main := jumpDispatchLabel (entryPC P P.main)
  initial := ()
  code
    | .inl pc =>
        match jumpTarget P pc with
        | some next => .goto fun _ => jumpDispatchLabel next
        | none => .goto fun _ => jumpFailLabel
    | .inr _ => .goto fun _ => jumpFailLabel

def jumpWholeCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (current : PC P) (input output : List Bool)
    (env values : List V) (frames : List (Frame P)) :
    (compile (jumpWholeDispatcher P)).Cfg where
  l := some (jumpDispatchLabel current)
  var := ()
  stk := vmBoundaryStacks P input output env values frames

def jumpWholeFailCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List V)
    (frames : List (Frame P)) : (compile (jumpWholeDispatcher P)).Cfg where
  l := some jumpFailLabel
  var := ()
  stk := vmBoundaryStacks P input output env values frames

theorem jumpWholeDispatcher_step {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (offset : Nat)
    (input output : List Bool) (env values : List V) (frames : List (Frame P))
    (hfetch : fetch P pc = .jump offset)
    (hadvance : advance pc offset = some next) :
    (compile (jumpWholeDispatcher P)).step
      (jumpWholeCfg P pc input output env values frames) =
    some (jumpWholeCfg P next input output env values frames) := by
  simp only [compile_step, Turing.TM2.step, jumpWholeCfg]
  have htarget : jumpTarget P pc = some next := by
    simp [jumpTarget, hfetch, hadvance]
  have hcode : (jumpWholeDispatcher P).code (jumpDispatchLabel pc) =
      TM2.Stmt.goto (fun _ => jumpDispatchLabel next) := by
    simp [jumpWholeDispatcher, jumpDispatchLabel, htarget]
  rw [hcode]
  rfl

theorem jumpWholeDispatcher_fail {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (input output : List Bool)
    (env values : List V) (frames : List (Frame P))
    (hfail : jumpTarget P pc = none) :
    (compile (jumpWholeDispatcher P)).step
      (jumpWholeCfg P pc input output env values frames) =
    some (jumpWholeFailCfg P input output env values frames) := by
  simp only [compile_step, Turing.TM2.step, jumpWholeCfg, jumpWholeFailCfg]
  have hcode : (jumpWholeDispatcher P).code (jumpDispatchLabel pc) =
      TM2.Stmt.goto (fun _ => jumpFailLabel) := by
    simp [jumpWholeDispatcher, jumpDispatchLabel, hfail]
  rw [hcode]
  rfl

end RegisterAutomata.PSpace.Lang.Runtime
