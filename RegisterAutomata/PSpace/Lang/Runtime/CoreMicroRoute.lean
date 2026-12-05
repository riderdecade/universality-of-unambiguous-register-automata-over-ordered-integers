import RegisterAutomata.PSpace.Lang.Runtime.PushLitWholeDispatcher
import RegisterAutomata.PSpace.Lang.Runtime.LoadWholeDispatcher
import RegisterAutomata.PSpace.Lang.Runtime.JumpWholeDispatcher
import RegisterAutomata.PSpace.Lang.Runtime.ApplyNilWholeDispatcher
import RegisterAutomata.PSpace.Lang.Runtime.ApplyIsNilWholeDispatcher
import RegisterAutomata.PSpace.Lang.Runtime.EnterLet
import RegisterAutomata.PSpace.Lang.Runtime.RestoreLetFrame
import RegisterAutomata.PSpace.Lang.Runtime.CallEntry
import RegisterAutomata.PSpace.Lang.Runtime.RestoreCallFrame
import RegisterAutomata.PSpace.Lang.Runtime.FoldNext
import RegisterAutomata.PSpace.Lang.Runtime.NatOps
import RegisterAutomata.PSpace.Lang.Runtime.NatUnary
import RegisterAutomata.PSpace.Lang.Runtime.ListTail

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

private def coreBranchStateProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := Unit
  Var := Option VTok
  main := ()
  initial := none
  code _ := .halt

structure CoreMicroRoute {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) where
  prog : Prog (vmLayout P)
  haltTarget : prog.Var → Option (PC P)

private def coreDummyRoute {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) : CoreMicroRoute P pc where
  prog := wholePushProg P pc
  haltTarget := fun _ => none

def coreMicroRoute {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) : CoreMicroRoute P pc :=
  match fetch P pc with
  | .pushLit _ => ⟨wholePushProg P pc, fun _ => advance pc 1⟩
  | .load _ => ⟨selectedLoadProg P pc, fun _ => advance pc 1⟩
  | .branch _ => ⟨coreBranchStateProg P, fun _ => advance pc 1⟩
  | .apply .nil 0 => ⟨applyNilMicroProg P pc, fun _ => advance pc 1⟩
  | .apply .isNil 1 => ⟨applyIsNilMicroProg P pc, fun _ => advance pc 1⟩
  | .enterLet => ⟨enterLetProg P, fun _ => advance pc 1⟩
  | .exitLet => ⟨restoreLetFrameProg P, fun _ => advance pc 1⟩
  | .call fn arity =>
      match advance pc 1 with
      | some returnPC =>
          if arity = P.arity fn then
            ⟨callEntryProg P returnPC arity, fun _ => some (entryPC P fn)⟩
          else coreDummyRoute P pc
      | none => coreDummyRoute P pc
  | .ret => ⟨restoreCallFrameProg P, restoreCallReturnPC?⟩
  | .apply .tail 1 => ⟨applyTailProg P, fun _ => advance pc 1⟩
  | .apply .succ 1 => ⟨applySuccProg P, fun _ => advance pc 1⟩
  | .apply .pred 1 => ⟨applyPredProg P, fun _ => advance pc 1⟩
  | .apply .isZero 1 => ⟨applyIsZeroProg P, fun _ => advance pc 1⟩
  | .apply .head 1 => ⟨applyHeadProg P, fun _ => advance pc 1⟩
  | .apply .cons 2 => ⟨applyConsProg P, fun _ => advance pc 1⟩
  | .apply .add 2 => ⟨applyAddOneProg P, fun _ => advance pc 1⟩
  | .apply .sub 2 => ⟨applySubOneProg P, fun _ => advance pc 1⟩
  | .apply .eq 2 => ⟨applyEqZeroProg P, fun _ => advance pc 1⟩
  | .foldInit exitOffset =>
      ⟨foldInitProg P, fun var =>
        match var with
        | .inr (.inr (.inl _)) => advance pc exitOffset
        | .inr (.inr (.inr _)) => advance pc 1
        | _ => none⟩
  | .foldNext backOffset =>
      ⟨foldNextProg P, fun var =>
        match var with
        | .inr (.inr (.inl _)) => advance pc 1
        | .inr (.inr (.inr _)) => retreat pc backOffset
        | _ => none⟩
  | _ => coreDummyRoute P pc

/-- PC-indexed microcode for the first unified subset.  Unsupported PCs carry
an unreachable empty writer fiber so that the global control types stay finite. -/
def coreMicroProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) : Prog (vmLayout P) :=
  (coreMicroRoute P pc).prog

def coreMicroHaltTarget {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) :
    (coreMicroProg P pc).Var → Option (PC P) :=
  (coreMicroRoute P pc).haltTarget

@[simp] theorem coreMicroRoute_call_eq
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc returnPC : PC P) (fn : F) (arity : Nat)
    (hfetch : fetch P pc = .call fn arity)
    (hreturn : advance pc 1 = some returnPC)
    (harity : arity = P.arity fn) : coreMicroRoute P pc =
    { prog := callEntryProg P returnPC arity
      haltTarget := fun _ => some (entryPC P fn) } := by
  unfold coreMicroRoute
  rw [hfetch, hreturn]
  simp only [harity, ↓reduceIte]

@[simp] theorem coreMicroRoute_ret_eq
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (hfetch : fetch P pc = .ret) :
    coreMicroRoute P pc =
      { prog := restoreCallFrameProg P
        haltTarget := restoreCallReturnPC? } := by
  unfold coreMicroRoute
  rw [hfetch]

theorem coreMicroHaltTarget_transport
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (R : CoreMicroRoute P pc)
    (h : coreMicroRoute P pc = R) (v : R.prog.Var) :
    (coreMicroRoute P pc).haltTarget
        ((congrArg CoreMicroRoute.prog h).symm ▸ v) =
      R.haltTarget v := by
  cases h
  rfl

@[simp] theorem coreMicroHaltTarget_call_initial
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc returnPC : PC P) (fn : F) (arity : Nat)
    (hfetch : fetch P pc = .call fn arity)
    (hreturn : advance pc 1 = some returnPC)
    (harity : arity = P.arity fn) :
    coreMicroHaltTarget P pc (coreMicroProg P pc).initial =
      some (entryPC P fn) := by
  unfold coreMicroHaltTarget coreMicroProg
  rw [coreMicroRoute_call_eq P pc returnPC fn arity hfetch hreturn harity]

@[simp] theorem coreMicroProg_enterLet_of_fetch
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (hfetch : fetch P pc = .enterLet) :
    coreMicroProg P pc = enterLetProg P := by
  simp [coreMicroProg, coreMicroRoute, hfetch]

@[simp] theorem coreMicroRoute_prog_enterLet_of_fetch
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (hfetch : fetch P pc = .enterLet) :
    (coreMicroRoute P pc).prog = enterLetProg P := by
  simp [coreMicroRoute, hfetch]

@[simp] theorem coreMicroProg_exitLet_of_fetch
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (hfetch : fetch P pc = .exitLet) :
    coreMicroProg P pc = restoreLetFrameProg P := by
  simp [coreMicroProg, coreMicroRoute, hfetch]

@[simp] theorem coreMicroRoute_prog_exitLet_of_fetch
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (hfetch : fetch P pc = .exitLet) :
    (coreMicroRoute P pc).prog = restoreLetFrameProg P := by
  simp [coreMicroRoute, hfetch]

@[simp] theorem coreMicroProg_ret_of_fetch
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (hfetch : fetch P pc = .ret) :
    coreMicroProg P pc = restoreCallFrameProg P := by
  simp [coreMicroProg, coreMicroRoute, hfetch]

@[simp] theorem coreMicroRoute_prog_ret_of_fetch
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (hfetch : fetch P pc = .ret) :
    (coreMicroRoute P pc).prog = restoreCallFrameProg P := by
  simp [coreMicroRoute, hfetch]

def CoreMicroSupported {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) : Prop :=
  (∃ value, fetch P pc = .pushLit value) ∨
    (∃ index, fetch P pc = .load index) ∨
      fetch P pc = .apply .nil 0 ∨ fetch P pc = .apply .isNil 1 ∨
        fetch P pc = .enterLet ∨ fetch P pc = .exitLet

def CoreRoutedSupported {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) : Prop :=
  (∃ fn arity returnPC, fetch P pc = .call fn arity ∧
    advance pc 1 = some returnPC ∧ arity = P.arity fn) ∨
  (fetch P pc = .ret ∨ (∃ e, fetch P pc = .foldInit e) ∨
    (∃ b, fetch P pc = .foldNext b) ∨ fetch P pc = .apply .tail 1 ∨
    fetch P pc = .apply .head 1 ∨ fetch P pc = .apply .cons 2 ∨
    fetch P pc = .apply .add 2 ∨ fetch P pc = .apply .sub 2 ∨
    fetch P pc = .apply .eq 2 ∨ fetch P pc = .apply .succ 1 ∨
    fetch P pc = .apply .pred 1 ∨ fetch P pc = .apply .isZero 1)

end RegisterAutomata.PSpace.Lang.Runtime
