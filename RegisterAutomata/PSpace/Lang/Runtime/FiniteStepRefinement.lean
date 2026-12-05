import RegisterAutomata.PSpace.Lang.Runtime.CoreSubsetCallDispatcher
import RegisterAutomata.PSpace.Lang.Runtime.CoreSubsetOps
import RegisterAutomata.PSpace.Lang.Runtime.CoreSubsetFold
import RegisterAutomata.PSpace.Lang.Runtime.CoreSubsetLetDispatcher

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

/-- A local macro certificate.  Its space field bounds every configuration of
this one finite-machine macro only; it is not the final linear-space theorem
for an arbitrarily long VM trace. -/
def MacroRunWithin {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (initial final : (compile (coreSubsetDispatcher P)).Cfg)
    (time peak : Nat) : Prop :=
  cfgRun (coreSubsetDispatcher P) initial time = some final ∧
    ∀ elapsed, elapsed ≤ time → ∀ cfg,
      cfgRun (coreSubsetDispatcher P) initial elapsed = some cfg →
        total (vmLayout P) cfg.stk ≤ peak

theorem macroRunWithin_of_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (initial final : (compile (coreSubsetDispatcher P)).Cfg)
    (time : Nat)
    (run : cfgRun (coreSubsetDispatcher P) initial time = some final) :
    MacroRunWithin P initial final time
      (total (vmLayout P) initial.stk +
        time * (coreSubsetDispatcher P).pushBound) := by
  constructor
  · exact run
  · intro elapsed helapsed cfg hlive
    have htotal := cfgRun_total_le (coreSubsetDispatcher P) initial elapsed cfg hlive
    exact htotal.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right (coreSubsetDispatcher P).pushBound helapsed) _)

/-- Local macro certificates compose by taking the maximum of their peaks.
This max, rather than a sum over total trace time, is the operation needed by
the later PSPACE trace proof. -/
theorem MacroRunWithin.trans {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {first middle final : (compile (coreSubsetDispatcher P)).Cfg}
    {firstTime secondTime firstPeak secondPeak : Nat}
    (left : MacroRunWithin P first middle firstTime firstPeak)
    (right : MacroRunWithin P middle final secondTime secondPeak) :
    MacroRunWithin P first final (firstTime + secondTime)
      (max firstPeak secondPeak) := by
  constructor
  · rw [core_cfgRun_add, left.1]
    exact right.1
  · intro elapsed helapsed cfg hlive
    by_cases hprefix : elapsed ≤ firstTime
    · exact (left.2 elapsed hprefix cfg hlive).trans (Nat.le_max_left _ _)
    · let later := elapsed - firstTime
      have helapsed_eq : elapsed = firstTime + later := by
        simp only [later]
        omega
      have hlater : later ≤ secondTime := by
        simp only [later]
        omega
      have hlive' : cfgRun (coreSubsetDispatcher P) middle later = some cfg := by
        rw [helapsed_eq, core_cfgRun_add, left.1] at hlive
        exact hlive
      exact (right.2 later hlater cfg hlive').trans (Nat.le_max_right _ _)

/-- Canonical finite-stack encodings of abstract VM states.  Both constructors
use `vmBoundaryStacks`, so all restore/copy/depth scratch stacks are empty at
macro boundaries.  The second constructor records the source `ret` PC even
though the abstract successor has `pc = none`. -/
inductive CanonicalBoundary {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) :
    State P → (compile (coreSubsetDispatcher P)).Cfg → Prop
  | live (pc : PC P) (values env : List V) (frames : List (Frame P)) :
      CanonicalBoundary P input output
        { pc := some pc, values := values, env := env, frames := frames }
        (coreSubsetCfg P pc input output env values frames)
  | topHalt (sourceRet : PC P) (values env : List V) :
      CanonicalBoundary P input output
        { pc := none, values := values, env := env, frames := [] }
        (coreSubsetTopRetCfg P sourceRet input output env values)

/-- Exactly the abstract VM instructions already realized by the current
finite dispatcher.  Fold and every apply operation except nil/isNil are
intentionally absent. -/
inductive FiniteSupportedStep {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : State P → State P → Nat → Prop
  | pushLit (pc next : PC P) (value : V) (values env : List V)
      (frames : List (Frame P))
      (hfetch : fetch P pc = .pushLit value)
      (hnext : advance pc 1 = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := values, env := env, frames := frames }
        { pc := some next, values := value :: values, env := env, frames := frames }
        ((encodeV value).length + 2)
  | load (pc next : PC P) (pre : List V) (value : V)
      (suffix values : List V) (frames : List (Frame P))
      (hfetch : fetch P pc = .load pre.length)
      (hnext : advance pc 1 = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := values, env := pre ++ value :: suffix,
          frames := frames }
        { pc := some next, values := value :: values, env := pre ++ value :: suffix,
          frames := frames }
        (2 * encodedValuesSize pre + 3 * (encodeV value).length + 3)
  | applyNil (pc next : PC P) (values env : List V) (frames : List (Frame P))
      (hfetch : fetch P pc = .apply .nil 0)
      (hnext : advance pc 1 = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := values, env := env, frames := frames }
        { pc := some next, values := .list [] :: values, env := env, frames := frames }
        ((encodeV (.list [])).length + 2)
  | applyIsNil (pc next : PC P) (xs rest env : List V)
      (frames : List (Frame P))
      (hfetch : fetch P pc = .apply .isNil 1)
      (hnext : advance pc 1 = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := .list xs :: rest, env := env, frames := frames }
        { pc := some next,
          values := .nat (if xs.isEmpty then 1 else 0) :: rest,
          env := env, frames := frames }
        ((encodeV (.list xs)).length +
          (encodeV (.nat (if xs.isEmpty then 1 else 0))).length + 3)
  | jump (pc next : PC P) (offset : Nat) (values env : List V)
      (frames : List (Frame P))
      (hfetch : fetch P pc = .jump offset)
      (hnext : advance pc offset = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := values, env := env, frames := frames }
        { pc := some next, values := values, env := env, frames := frames } 1
  | branch (pc next : PC P) (falseOffset : Nat) (b : Bool)
      (rest env : List V) (frames : List (Frame P))
      (hfetch : fetch P pc = .branch falseOffset)
      (hnext : advance pc (if b then 1 else falseOffset) = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := .nat (if b then 1 else 0) :: rest,
          env := env, frames := frames }
        { pc := some next, values := rest, env := env, frames := frames } 1
  | enterLet (pc next : PC P) (value : V) (tail env : List V)
      (frames : List (Frame P))
      (hfetch : fetch P pc = .enterLet)
      (hnext : advance pc 1 = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := value :: tail, env := env, frames := frames }
        { pc := some next, values := tail, env := value :: env,
          frames := .letE env :: frames }
        (enterLetTime env value + 1)
  | exitLet (pc next : PC P) (current saved values : List V)
      (frames : List (Frame P))
      (hfetch : fetch P pc = .exitLet)
      (hnext : advance pc 1 = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := values, env := current,
          frames := .letE saved :: frames }
        { pc := some next, values := values, env := saved, frames := frames }
        (restoreLetFrameTime current saved + 1)
  | call (pc returnPC : PC P) (fn : F) (arity : Nat) (args : List V)
      (rest oldEnv : List V) (frames : List (Frame P))
      (hlength : args.length = arity)
      (hfetch : fetch P pc = .call fn arity)
      (hreturn : advance pc 1 = some returnPC)
      (harity : arity = P.arity fn) :
      FiniteSupportedStep P
        { pc := some pc, values := args.reverse ++ rest, env := oldEnv,
          frames := frames }
        { pc := some (entryPC P fn), values := rest, env := args,
          frames := .call returnPC oldEnv :: frames }
        (callEntryTime oldEnv args + 1)
  | ret (pc returnPC : PC P) (current saved values : List V)
      (frames : List (Frame P)) (hfetch : fetch P pc = .ret) :
      FiniteSupportedStep P
        { pc := some pc, values := values, env := current,
          frames := .call returnPC saved :: frames }
        { pc := some returnPC, values := values, env := saved, frames := frames }
        (restoreCallFrameTime current saved + 1)
  | foldInitZero (pc next : PC P) (e : Nat) (init : V) (rest env : List V)
      (frames : List (Frame P))
      (hfetch : fetch P pc = .foldInit e) (hnext : advance pc e = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := init :: .nat 0 :: rest, env := env,
          frames := frames }
        { pc := some next, values := init :: rest, env := env, frames := frames }
        (foldInitZeroTime init + 1)
  | foldInitPos (pc next : PC P) (e c : Nat) (init : V) (rest env : List V)
      (frames : List (Frame P))
      (hfetch : fetch P pc = .foldInit e) (hnext : advance pc 1 = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := init :: .nat (c + 1) :: rest, env := env,
          frames := frames }
        { pc := some next, values := rest, env := .nat 0 :: init :: env,
          frames := .fold 0 (c + 1) env :: frames }
        (foldInitPosTime c init env + 1)
  | foldNextFinal (pc next : PC P) (b : Nat) (current : List V) (result : V)
      (rest : List V) (index : Nat) (saved : List V) (frames : List (Frame P))
      (hfetch : fetch P pc = .foldNext b) (hnext : advance pc 1 = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := result :: rest, env := current,
          frames := .fold index 1 saved :: frames }
        { pc := some next, values := result :: rest, env := saved,
          frames := frames }
        (foldNextOneTime current index saved + 1)
  | foldNextIter (pc next : PC P) (b : Nat) (current : List V) (result : V)
      (rest : List V) (index r : Nat) (saved : List V) (frames : List (Frame P))
      (hfetch : fetch P pc = .foldNext b) (hnext : retreat pc b = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := result :: rest, env := current,
          frames := .fold index (r + 1 + 1) saved :: frames }
        { pc := some next, values := rest,
          env := .nat (index + 1) :: result :: saved,
          frames := .fold (index + 1) (r + 1) saved :: frames }
        (foldNextManyTime' current result index r saved + 1)
  | applyTailNonempty (pc next : PC P) (a : V) (xs rest env : List V)
      (frames : List (Frame P))
      (hfetch : fetch P pc = .apply .tail 1) (hnext : advance pc 1 = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := .list (a :: xs) :: rest, env := env,
          frames := frames }
        { pc := some next, values := .list xs :: rest, env := env,
          frames := frames }
        (applyTailNonemptyTime a + 1)
  | applyTailEmpty (pc next : PC P) (rest env : List V)
      (frames : List (Frame P))
      (hfetch : fetch P pc = .apply .tail 1) (hnext : advance pc 1 = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := .list [] :: rest, env := env, frames := frames }
        { pc := some next, values := .list [] :: rest, env := env,
          frames := frames }
        (applyTailEmptyTime + 1)
  | applyHead (pc next : PC P) (a : V) (xs rest env : List V)
      (frames : List (Frame P))
      (hfetch : fetch P pc = .apply .head 1) (hnext : advance pc 1 = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := .list (a :: xs) :: rest, env := env,
          frames := frames }
        { pc := some next, values := a :: rest, env := env, frames := frames }
        (applyHeadTime a xs + 1)
  | applyCons (pc next : PC P) (a : V) (xs rest env : List V)
      (frames : List (Frame P))
      (hfetch : fetch P pc = .apply .cons 2) (hnext : advance pc 1 = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := .list xs :: a :: rest, env := env,
          frames := frames }
        { pc := some next, values := .list (a :: xs) :: rest, env := env,
          frames := frames }
        (applyConsTime xs a + 1)
  | applyAddOne (pc next : PC P) (n : Nat) (rest env : List V)
      (frames : List (Frame P))
      (hfetch : fetch P pc = .apply .add 2) (hnext : advance pc 1 = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := .nat 1 :: .nat n :: rest, env := env,
          frames := frames }
        { pc := some next, values := .nat (n + 1) :: rest, env := env,
          frames := frames }
        (applyAddOneTime n + 1)
  | applySubOneZero (pc next : PC P) (rest env : List V)
      (frames : List (Frame P))
      (hfetch : fetch P pc = .apply .sub 2) (hnext : advance pc 1 = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := .nat 1 :: .nat 0 :: rest, env := env,
          frames := frames }
        { pc := some next, values := .nat 0 :: rest, env := env, frames := frames }
        (applySubOneZeroTime + 1)
  | applySubOneSucc (pc next : PC P) (m : Nat) (rest env : List V)
      (frames : List (Frame P))
      (hfetch : fetch P pc = .apply .sub 2) (hnext : advance pc 1 = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := .nat 1 :: .nat (m + 1) :: rest, env := env,
          frames := frames }
        { pc := some next, values := .nat m :: rest, env := env, frames := frames }
        (applySubOneSuccTime m + 1)
  | applyEqZeroZero (pc next : PC P) (rest env : List V)
      (frames : List (Frame P))
      (hfetch : fetch P pc = .apply .eq 2) (hnext : advance pc 1 = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := .nat 0 :: .nat 0 :: rest, env := env,
          frames := frames }
        { pc := some next, values := .nat 1 :: rest, env := env, frames := frames }
        (applyEqZeroZeroTime + 1)
  | applyEqZeroPos (pc next : PC P) (m : Nat) (rest env : List V)
      (frames : List (Frame P))
      (hfetch : fetch P pc = .apply .eq 2) (hnext : advance pc 1 = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := .nat 0 :: .nat (m + 1) :: rest, env := env,
          frames := frames }
        { pc := some next, values := .nat 0 :: rest, env := env, frames := frames }
        (applyEqZeroPosTime m + 1)
  | applySucc (pc next : PC P) (n : Nat) (rest env : List V)
      (frames : List (Frame P))
      (hfetch : fetch P pc = .apply .succ 1) (hnext : advance pc 1 = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := .nat n :: rest, env := env, frames := frames }
        { pc := some next, values := .nat (n + 1) :: rest, env := env,
          frames := frames }
        (natSuccValueTime n + 1)
  | applyPredZero (pc next : PC P) (rest env : List V)
      (frames : List (Frame P))
      (hfetch : fetch P pc = .apply .pred 1) (hnext : advance pc 1 = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := .nat 0 :: rest, env := env, frames := frames }
        { pc := some next, values := .nat 0 :: rest, env := env, frames := frames }
        (applyPredZeroTime + 1)
  | applyPredSucc (pc next : PC P) (m : Nat) (rest env : List V)
      (frames : List (Frame P))
      (hfetch : fetch P pc = .apply .pred 1) (hnext : advance pc 1 = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := .nat (m + 1) :: rest, env := env,
          frames := frames }
        { pc := some next, values := .nat m :: rest, env := env, frames := frames }
        (applyPredSuccTime m + 1)
  | applyIsZeroZero (pc next : PC P) (rest env : List V)
      (frames : List (Frame P))
      (hfetch : fetch P pc = .apply .isZero 1) (hnext : advance pc 1 = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := .nat 0 :: rest, env := env, frames := frames }
        { pc := some next, values := .nat 1 :: rest, env := env, frames := frames }
        (applyIsZeroZeroTime + 1)
  | applyIsZeroPos (pc next : PC P) (m : Nat) (rest env : List V)
      (frames : List (Frame P))
      (hfetch : fetch P pc = .apply .isZero 1) (hnext : advance pc 1 = some next) :
      FiniteSupportedStep P
        { pc := some pc, values := .nat (m + 1) :: rest, env := env,
          frames := frames }
        { pc := some next, values := .nat 0 :: rest, env := env, frames := frames }
        (applyIsZeroPosTime m + 1)
  | topRet (pc : PC P) (values env : List V)
      (hfetch : fetch P pc = .ret) :
      FiniteSupportedStep P
        { pc := some pc, values := values, env := env, frames := [] }
        { pc := none, values := values, env := env, frames := [] } 2

theorem FiniteSupportedStep.vm_step {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {before after : State P} {time : Nat}
    (h : FiniteSupportedStep P before after time) : step before = some after := by
  cases h with
  | pushLit pc next value values env frames hfetch hnext =>
      simp [step, hfetch, hnext]
  | load pc next pre value suffix values frames hfetch hnext =>
      simp [step, hfetch, hnext]
  | applyNil pc next values env frames hfetch hnext =>
      simp only [step]
      rw [hfetch]
      simp only [takeArgs, Nat.zero_le, ↓reduceIte, List.take_zero,
        List.reverse_nil, List.drop_zero, Option.bind_eq_bind, hnext,
        Option.bind_some]
      rfl
  | applyIsNil pc next xs rest env frames hfetch hnext =>
      simp only [step]
      rw [hfetch]
      simp only
      have htake : takeArgs 1 (.list xs :: rest) = some ([.list xs], rest) := by
        simp [takeArgs]
      rw [htake]
      simp only [hnext]
      rfl
  | jump pc next offset values env frames hfetch hnext =>
      simp [step, hfetch, hnext]
  | branch pc next falseOffset b rest env frames hfetch hnext =>
      cases b <;> simp_all [step]
  | enterLet pc next value tail env frames hfetch hnext =>
      simp [step, hfetch, hnext]
  | exitLet pc next current saved values frames hfetch hnext =>
      simp [step, hfetch, hnext]
  | call pc returnPC fn arity args rest oldEnv frames hlength hfetch hreturn harity =>
      simp only [step]
      rw [hfetch, hreturn]
      simp only
      have htake : takeArgs arity (args.reverse ++ rest) = some (args, rest) := by
        rw [← hlength]
        exact takeArgs_reverse_append args rest
      rw [htake]
      simp [hlength, harity]
  | ret pc returnPC current saved values frames hfetch =>
      simp [step, hfetch]
  | applyTailNonempty pc next a xs rest env frames hfetch hnext =>
      simp only [step]
      rw [hfetch]
      simp only
      have htake : takeArgs 1 (.list (a :: xs) :: rest) =
          some ([.list (a :: xs)], rest) := by simp [takeArgs]
      rw [htake]
      simp [evalOp, hnext]
  | applyTailEmpty pc next rest env frames hfetch hnext =>
      simp only [step]
      rw [hfetch]
      simp only
      have htake : takeArgs 1 (.list [] :: rest) = some ([.list []], rest) := by
        simp [takeArgs]
      rw [htake]
      simp [evalOp, hnext]
  | applyHead pc next a xs rest env frames hfetch hnext =>
      simp only [step]
      rw [hfetch]
      simp only
      have htake : takeArgs 1 (.list (a :: xs) :: rest) =
          some ([.list (a :: xs)], rest) := by simp [takeArgs]
      rw [htake]
      simp [evalOp, hnext]
  | applyCons pc next a xs rest env frames hfetch hnext =>
      simp only [step]
      rw [hfetch]
      simp only
      have htake : takeArgs 2 (.list xs :: a :: rest) =
          some ([a, .list xs], rest) := by simp [takeArgs]
      rw [htake]
      simp [evalOp, hnext]
  | applyAddOne pc next n rest env frames hfetch hnext =>
      simp only [step]
      rw [hfetch]
      simp only
      have htake : takeArgs 2 (.nat 1 :: .nat n :: rest) =
          some ([.nat n, .nat 1], rest) := by simp [takeArgs]
      rw [htake]
      simp [evalOp, hnext]
  | applySubOneZero pc next rest env frames hfetch hnext =>
      simp only [step]
      rw [hfetch]
      simp only
      have htake : takeArgs 2 (.nat 1 :: .nat 0 :: rest) =
          some ([.nat 0, .nat 1], rest) := by simp [takeArgs]
      rw [htake]
      simp [evalOp, hnext]
  | applySubOneSucc pc next m rest env frames hfetch hnext =>
      simp only [step]
      rw [hfetch]
      simp only
      have htake : takeArgs 2 (.nat 1 :: .nat (m + 1) :: rest) =
          some ([.nat (m + 1), .nat 1], rest) := by simp [takeArgs]
      rw [htake]
      simp [evalOp, hnext]
  | applyEqZeroZero pc next rest env frames hfetch hnext =>
      simp only [step]
      rw [hfetch]
      simp only
      have htake : takeArgs 2 (.nat 0 :: .nat 0 :: rest) =
          some ([.nat 0, .nat 0], rest) := by simp [takeArgs]
      rw [htake]
      simp [evalOp, hnext]
  | applyEqZeroPos pc next m rest env frames hfetch hnext =>
      simp only [step]
      rw [hfetch]
      simp only
      have htake : takeArgs 2 (.nat 0 :: .nat (m + 1) :: rest) =
          some ([.nat (m + 1), .nat 0], rest) := by simp [takeArgs]
      rw [htake]
      simp [evalOp, hnext]
  | applySucc pc next n rest env frames hfetch hnext =>
      simp only [step]
      rw [hfetch]
      simp only
      have htake : takeArgs 1 (.nat n :: rest) = some ([.nat n], rest) := by
        simp [takeArgs]
      rw [htake]
      simp [evalOp, hnext]
  | applyPredZero pc next rest env frames hfetch hnext =>
      simp only [step]
      rw [hfetch]
      simp only
      have htake : takeArgs 1 (.nat 0 :: rest) = some ([.nat 0], rest) := by
        simp [takeArgs]
      rw [htake]
      simp [evalOp, hnext]
  | applyPredSucc pc next m rest env frames hfetch hnext =>
      simp only [step]
      rw [hfetch]
      simp only
      have htake : takeArgs 1 (.nat (m + 1) :: rest) = some ([.nat (m + 1)], rest) := by
        simp [takeArgs]
      rw [htake]
      simp [evalOp, hnext]
  | applyIsZeroZero pc next rest env frames hfetch hnext =>
      simp only [step]
      rw [hfetch]
      simp only
      have htake : takeArgs 1 (.nat 0 :: rest) = some ([.nat 0], rest) := by
        simp [takeArgs]
      rw [htake]
      simp [evalOp, hnext]
  | applyIsZeroPos pc next m rest env frames hfetch hnext =>
      simp only [step]
      rw [hfetch]
      simp only
      have htake : takeArgs 1 (.nat (m + 1) :: rest) = some ([.nat (m + 1)], rest) := by
        simp [takeArgs]
      rw [htake]
      simp [evalOp, hnext]
  | topRet pc values env hfetch =>
      simp [step, hfetch]
  | foldInitZero pc next e init rest env frames hfetch hnext =>
      simp [step, hfetch, hnext]
  | foldInitPos pc next e c init rest env frames hfetch hnext =>
      simp [step, hfetch, hnext]
  | foldNextFinal pc next b current result rest index saved frames hfetch hnext =>
      simp [step, hfetch, hnext]
  | foldNextIter pc next b current result rest index r saved frames hfetch hnext =>
      simp [step, hfetch, hnext]

/-- Every currently supported abstract step is realized by one exact finite
macro between canonical boundaries, with a local (not global trace) peak. -/
theorem FiniteSupportedStep.refines {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {before after : State P} {time : Nat}
    (h : FiniteSupportedStep P before after time) :
    ∃ initial final,
      CanonicalBoundary P [] [] before initial ∧
      CanonicalBoundary P [] [] after final ∧
      MacroRunWithin P initial final time
        (total (vmLayout P) initial.stk +
          time * (coreSubsetDispatcher P).pushBound) := by
  cases h with
  | pushLit pc next value values env frames hfetch hnext =>
      refine ⟨coreSubsetCfg P pc [] [] env values frames,
        coreSubsetCfg P next [] [] env (value :: values) frames,
        .live pc values env frames, .live next (value :: values) env frames, ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_pushLit_run P pc next value [] [] env values frames hfetch hnext)
  | load pc next pre value suffix values frames hfetch hnext =>
      refine ⟨coreSubsetCfg P pc [] [] (pre ++ value :: suffix) values frames,
        coreSubsetCfg P next [] [] (pre ++ value :: suffix) (value :: values) frames,
        .live pc values (pre ++ value :: suffix) frames,
        .live next (value :: values) (pre ++ value :: suffix) frames, ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_load_run P pc next pre.length pre value suffix values frames
          hfetch rfl hnext)
  | applyNil pc next values env frames hfetch hnext =>
      refine ⟨coreSubsetCfg P pc [] [] env values frames,
        coreSubsetCfg P next [] [] env (.list [] :: values) frames,
        .live pc values env frames, .live next (.list [] :: values) env frames, ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_applyNil_run P pc next [] [] env values frames hfetch hnext)
  | applyIsNil pc next xs rest env frames hfetch hnext =>
      refine ⟨coreSubsetCfg P pc [] [] env (.list xs :: rest) frames,
        coreSubsetCfg P next [] [] env
          (.nat (if xs.isEmpty then 1 else 0) :: rest) frames,
        .live pc (.list xs :: rest) env frames,
        .live next (.nat (if xs.isEmpty then 1 else 0) :: rest) env frames, ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_applyIsNil_run P pc next xs rest [] [] env frames hfetch hnext)
  | jump pc next offset values env frames hfetch hnext =>
      have hstep := coreSubset_jump_step P pc next offset [] [] env values frames
        hfetch hnext
      have hrun : cfgRun (coreSubsetDispatcher P)
          (coreSubsetCfg P pc [] [] env values frames) 1 =
          some (coreSubsetCfg P next [] [] env values frames) := by
        simpa [cfgRun] using hstep
      refine ⟨coreSubsetCfg P pc [] [] env values frames,
        coreSubsetCfg P next [] [] env values frames,
        .live pc values env frames, .live next values env frames, ?_⟩
      exact macroRunWithin_of_run P _ _ _ hrun
  | branch pc next falseOffset b rest env frames hfetch hnext =>
      have hstep := coreSubset_branch_step P pc next falseOffset b [] [] env rest
        frames hfetch hnext
      have hrun : cfgRun (coreSubsetDispatcher P)
          (coreSubsetCfg P pc [] [] env
            (.nat (if b then 1 else 0) :: rest) frames) 1 =
          some (coreSubsetCfg P next [] [] env rest frames) := by
        simpa [cfgRun] using hstep
      refine ⟨coreSubsetCfg P pc [] [] env
          (.nat (if b then 1 else 0) :: rest) frames,
        coreSubsetCfg P next [] [] env rest frames,
        .live pc (.nat (if b then 1 else 0) :: rest) env frames,
        .live next rest env frames, ?_⟩
      exact macroRunWithin_of_run P _ _ _ hrun
  | enterLet pc next value tail env frames hfetch hnext =>
      refine ⟨coreSubsetCfg P pc [] [] env (value :: tail) frames,
        coreSubsetCfg P next [] [] (value :: env) tail (.letE env :: frames),
        .live pc (value :: tail) env frames,
        .live next tail (value :: env) (.letE env :: frames), ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_enterLet_run P pc next value tail env [] [] frames hfetch hnext)
  | exitLet pc next current saved values frames hfetch hnext =>
      refine ⟨coreSubsetCfg P pc [] [] current values (.letE saved :: frames),
        coreSubsetCfg P next [] [] saved values frames,
        .live pc values current (.letE saved :: frames),
        .live next values saved frames, ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_exitLet_run P pc next current saved values [] [] frames
          hfetch hnext)
  | call pc returnPC fn arity args rest oldEnv frames hlength hfetch hreturn harity =>
      refine ⟨coreSubsetCfg P pc [] [] oldEnv (args.reverse ++ rest) frames,
        coreSubsetCfg P (entryPC P fn) [] [] args rest
          (.call returnPC oldEnv :: frames),
        .live pc (args.reverse ++ rest) oldEnv frames,
        .live (entryPC P fn) rest args (.call returnPC oldEnv :: frames), ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_call_run P pc returnPC fn arity args hlength rest oldEnv
          [] [] frames hfetch hreturn harity)
  | ret pc returnPC current saved values frames hfetch =>
      refine ⟨coreSubsetCfg P pc [] [] current values
          (.call returnPC saved :: frames),
        coreSubsetCfg P returnPC [] [] saved values frames,
        .live pc values current (.call returnPC saved :: frames),
        .live returnPC values saved frames, ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_ret_run P pc returnPC current saved values [] [] frames hfetch)
  | foldInitZero pc next e init rest env frames hfetch hnext =>
      refine ⟨coreSubsetCfg P pc [] [] env (init :: .nat 0 :: rest) frames,
        coreSubsetCfg P next [] [] env (init :: rest) frames,
        .live pc (init :: .nat 0 :: rest) env frames,
        .live next (init :: rest) env frames, ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_foldInitZero_run P pc next e init rest env [] [] frames
          hfetch hnext)
  | foldInitPos pc next e c init rest env frames hfetch hnext =>
      refine ⟨coreSubsetCfg P pc [] [] env (init :: .nat (c + 1) :: rest) frames,
        coreSubsetCfg P next [] [] (.nat 0 :: init :: env) rest
          (.fold 0 (c + 1) env :: frames),
        .live pc (init :: .nat (c + 1) :: rest) env frames,
        .live next rest (.nat 0 :: init :: env) (.fold 0 (c + 1) env :: frames),
        ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_foldInitPos_run P pc next e c init rest env [] [] frames
          hfetch hnext)
  | foldNextFinal pc next b current result rest index saved frames hfetch hnext =>
      refine ⟨coreSubsetCfg P pc [] [] current (result :: rest)
          (.fold index 1 saved :: frames),
        coreSubsetCfg P next [] [] saved (result :: rest) frames,
        .live pc (result :: rest) current (.fold index 1 saved :: frames),
        .live next (result :: rest) saved frames, ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_foldNextFinal_run P pc next b current result rest index saved
          [] [] frames hfetch hnext)
  | foldNextIter pc next b current result rest index r saved frames hfetch hnext =>
      refine ⟨coreSubsetCfg P pc [] [] current (result :: rest)
          (.fold index (r + 1 + 1) saved :: frames),
        coreSubsetCfg P next [] []
          (.nat (index + 1) :: result :: saved) rest
          (.fold (index + 1) (r + 1) saved :: frames),
        .live pc (result :: rest) current (.fold index (r + 1 + 1) saved :: frames),
        .live next rest (.nat (index + 1) :: result :: saved)
          (.fold (index + 1) (r + 1) saved :: frames), ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_foldNextIter_run P pc next b current result rest index r saved
          [] [] frames hfetch hnext)
  | applyTailNonempty pc next a xs rest env frames hfetch hnext =>
      refine ⟨coreSubsetCfg P pc [] [] env (.list (a :: xs) :: rest) frames,
        coreSubsetCfg P next [] [] env (.list xs :: rest) frames,
        .live pc (.list (a :: xs) :: rest) env frames,
        .live next (.list xs :: rest) env frames, ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_applyTailNonempty_run P pc next a xs rest env [] [] frames hfetch hnext)
  | applyTailEmpty pc next rest env frames hfetch hnext =>
      refine ⟨coreSubsetCfg P pc [] [] env (.list [] :: rest) frames,
        coreSubsetCfg P next [] [] env (.list [] :: rest) frames,
        .live pc (.list [] :: rest) env frames,
        .live next (.list [] :: rest) env frames, ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_applyTailEmpty_run P pc next rest env [] [] frames hfetch hnext)
  | applyHead pc next a xs rest env frames hfetch hnext =>
      refine ⟨coreSubsetCfg P pc [] [] env (.list (a :: xs) :: rest) frames,
        coreSubsetCfg P next [] [] env (a :: rest) frames,
        .live pc (.list (a :: xs) :: rest) env frames,
        .live next (a :: rest) env frames, ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_applyHead_run P pc next a xs rest env [] [] frames hfetch hnext)
  | applyCons pc next a xs rest env frames hfetch hnext =>
      refine ⟨coreSubsetCfg P pc [] [] env (.list xs :: a :: rest) frames,
        coreSubsetCfg P next [] [] env (.list (a :: xs) :: rest) frames,
        .live pc (.list xs :: a :: rest) env frames,
        .live next (.list (a :: xs) :: rest) env frames, ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_applyCons_run P pc next a xs rest env [] [] frames hfetch hnext)
  | applyAddOne pc next n rest env frames hfetch hnext =>
      refine ⟨coreSubsetCfg P pc [] [] env (.nat 1 :: .nat n :: rest) frames,
        coreSubsetCfg P next [] [] env (.nat (n + 1) :: rest) frames,
        .live pc (.nat 1 :: .nat n :: rest) env frames,
        .live next (.nat (n + 1) :: rest) env frames, ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_applyAddOne_run P pc next n rest env [] [] frames hfetch hnext)
  | applySubOneZero pc next rest env frames hfetch hnext =>
      refine ⟨coreSubsetCfg P pc [] [] env (.nat 1 :: .nat 0 :: rest) frames,
        coreSubsetCfg P next [] [] env (.nat 0 :: rest) frames,
        .live pc (.nat 1 :: .nat 0 :: rest) env frames,
        .live next (.nat 0 :: rest) env frames, ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_applySubOneZero_run P pc next rest env [] [] frames hfetch hnext)
  | applySubOneSucc pc next m rest env frames hfetch hnext =>
      refine ⟨coreSubsetCfg P pc [] [] env (.nat 1 :: .nat (m + 1) :: rest) frames,
        coreSubsetCfg P next [] [] env (.nat m :: rest) frames,
        .live pc (.nat 1 :: .nat (m + 1) :: rest) env frames,
        .live next (.nat m :: rest) env frames, ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_applySubOneSucc_run P pc next m rest env [] [] frames hfetch hnext)
  | applyEqZeroZero pc next rest env frames hfetch hnext =>
      refine ⟨coreSubsetCfg P pc [] [] env (.nat 0 :: .nat 0 :: rest) frames,
        coreSubsetCfg P next [] [] env (.nat 1 :: rest) frames,
        .live pc (.nat 0 :: .nat 0 :: rest) env frames,
        .live next (.nat 1 :: rest) env frames, ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_applyEqZeroZero_run P pc next rest env [] [] frames hfetch hnext)
  | applyEqZeroPos pc next m rest env frames hfetch hnext =>
      refine ⟨coreSubsetCfg P pc [] [] env (.nat 0 :: .nat (m + 1) :: rest) frames,
        coreSubsetCfg P next [] [] env (.nat 0 :: rest) frames,
        .live pc (.nat 0 :: .nat (m + 1) :: rest) env frames,
        .live next (.nat 0 :: rest) env frames, ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_applyEqZeroPos_run P pc next m rest env [] [] frames hfetch hnext)
  | applySucc pc next n rest env frames hfetch hnext =>
      refine ⟨coreSubsetCfg P pc [] [] env (.nat n :: rest) frames,
        coreSubsetCfg P next [] [] env (.nat (n + 1) :: rest) frames,
        .live pc (.nat n :: rest) env frames,
        .live next (.nat (n + 1) :: rest) env frames, ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_applySucc_run P pc next n rest env [] [] frames hfetch hnext)
  | applyPredZero pc next rest env frames hfetch hnext =>
      refine ⟨coreSubsetCfg P pc [] [] env (.nat 0 :: rest) frames,
        coreSubsetCfg P next [] [] env (.nat 0 :: rest) frames,
        .live pc (.nat 0 :: rest) env frames,
        .live next (.nat 0 :: rest) env frames, ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_applyPredZero_run P pc next rest env [] [] frames hfetch hnext)
  | applyPredSucc pc next m rest env frames hfetch hnext =>
      refine ⟨coreSubsetCfg P pc [] [] env (.nat (m + 1) :: rest) frames,
        coreSubsetCfg P next [] [] env (.nat m :: rest) frames,
        .live pc (.nat (m + 1) :: rest) env frames,
        .live next (.nat m :: rest) env frames, ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_applyPredSucc_run P pc next m rest env [] [] frames hfetch hnext)
  | applyIsZeroZero pc next rest env frames hfetch hnext =>
      refine ⟨coreSubsetCfg P pc [] [] env (.nat 0 :: rest) frames,
        coreSubsetCfg P next [] [] env (.nat 1 :: rest) frames,
        .live pc (.nat 0 :: rest) env frames,
        .live next (.nat 1 :: rest) env frames, ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_applyIsZeroZero_run P pc next rest env [] [] frames hfetch hnext)
  | applyIsZeroPos pc next m rest env frames hfetch hnext =>
      refine ⟨coreSubsetCfg P pc [] [] env (.nat (m + 1) :: rest) frames,
        coreSubsetCfg P next [] [] env (.nat 0 :: rest) frames,
        .live pc (.nat (m + 1) :: rest) env frames,
        .live next (.nat 0 :: rest) env frames, ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_applyIsZeroPos_run P pc next m rest env [] [] frames hfetch hnext)
  | topRet pc values env hfetch =>
      refine ⟨coreSubsetCfg P pc [] [] env values [],
        coreSubsetTopRetCfg P pc [] [] env values,
        .live pc values env [], .topHalt pc values env, ?_⟩
      exact macroRunWithin_of_run P _ _ _
        (coreSubset_topRet_run P pc [] [] env values hfetch)

end RegisterAutomata.PSpace.Lang.Runtime
