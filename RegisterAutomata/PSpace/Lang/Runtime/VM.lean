import RegisterAutomata.PSpace.Lang.Runtime.Bytecode

namespace RegisterAutomata.PSpace.Lang.Runtime

open scoped Classical

inductive Frame {F : Type} [Fintype F] [DecidableEq F] (P : Program F)
  | call (returnPC : PC P) (savedEnv : List V)
  | letE (savedEnv : List V)
  | fold (index remaining : ℕ) (savedEnv : List V)
  deriving Repr

structure State {F : Type} [Fintype F] [DecidableEq F] (P : Program F) where
  pc : Option (PC P)
  values : List V
  env : List V
  frames : List (Frame P)
  deriving Repr

def advance {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (pc : PC P) (offset : ℕ) : Option (PC P) :=
  if h : pc.2.val + offset < (functionCode P pc.1).length then
    some ⟨pc.1, ⟨pc.2.val + offset, h⟩⟩
  else none

def retreat {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (pc : PC P) (offset : ℕ) : Option (PC P) :=
  if h : offset ≤ pc.2.val then
    some ⟨pc.1, ⟨pc.2.val - offset, by
      exact lt_of_le_of_lt (Nat.sub_le _ _) pc.2.isLt⟩⟩
  else none

def takeArgs (arity : ℕ) (values : List V) : Option (List V × List V) :=
  if arity ≤ values.length then
    some ((values.take arity).reverse, values.drop arity)
  else none

@[simp] theorem takeArgs_reverse_append (vs tail : List V) :
    takeArgs vs.length (vs.reverse ++ tail) = some (vs, tail) := by
  have hlen : vs.length ≤ (vs.reverse ++ tail).length := by simp
  unfold takeArgs
  rw [if_pos hlen]
  have ht : (vs.reverse ++ tail).take vs.length = vs.reverse := by
    simp
  have hd : (vs.reverse ++ tail).drop vs.length = tail := by
    simp
  rw [ht, hd, List.reverse_reverse]

noncomputable def step {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} : State P → Option (State P)
  | ⟨none, _, _, _⟩ => none
  | s@⟨some pc, values, env, frames⟩ =>
      match fetch P pc with
      | .pushLit value => do
          let next ← advance pc 1
          return { s with pc := some next, values := value :: values }
      | .load index => do
          let value ← env[index]?
          let next ← advance pc 1
          return { s with pc := some next, values := value :: values }
      | .apply op arity => do
          let (args, rest) ← takeArgs arity values
          let value ← evalOp op args
          let next ← advance pc 1
          return { s with pc := some next, values := value :: rest }
      | .branch falseOffset => do
          let value :: rest := values | none
          let offset ← match value with
            | .nat 0 => some falseOffset
            | .nat 1 => some 1
            | _ => none
          let next ← advance pc offset
          return { s with pc := some next, values := rest }
      | .jump offset => do
          let next ← advance pc offset
          return { s with pc := some next }
      | .enterLet => do
          let value :: rest := values | none
          let next ← advance pc 1
          return ⟨some next, rest, value :: env, .letE env :: frames⟩
      | .exitLet => do
          let .letE saved :: restFrames := frames | none
          let next ← advance pc 1
          return { s with pc := some next, env := saved, frames := restFrames }
      | .call fn arity => do
          let (args, rest) ← takeArgs arity values
          let returnPC ← advance pc 1
          if args.length = P.arity fn then
            return ⟨some (entryPC P fn), rest, args, .call returnPC env :: frames⟩
          else none
      | .foldInit exitOffset => do
          let init :: .nat count :: rest := values | none
          if count = 0 then do
            let next ← advance pc exitOffset
            return { s with pc := some next, values := init :: rest }
          else do
            let next ← advance pc 1
            return ⟨some next, rest, [.nat 0, init] ++ env,
              .fold 0 count env :: frames⟩
      | .foldNext backOffset => do
          let result :: restValues := values | none
          let .fold index remaining saved :: restFrames := frames | none
          if remaining = 1 then do
            let next ← advance pc 1
            return ⟨some next, result :: restValues, saved, restFrames⟩
          else if 1 < remaining then do
            let next ← retreat pc backOffset
            return ⟨some next, restValues, [.nat (index + 1), result] ++ saved,
              .fold (index + 1) (remaining - 1) saved :: restFrames⟩
          else none
      | .ret =>
          match frames with
          | [] => some { s with pc := none }
          | .call returnPC saved :: rest =>
              some { s with pc := some returnPC, env := saved, frames := rest }
          | _ => none

noncomputable def runN {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} : ℕ → State P → Option (State P)
  | 0, s => some s
  | n + 1, s => step s >>= runN n

inductive Steps {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} : ℕ → State P → State P → Prop
  | zero (s : State P) : Steps 0 s s
  | succ {n : ℕ} {s next out : State P}
      (head : step s = some next) (tail : Steps n next out) :
      Steps (n + 1) s out

theorem runN_eq_some_iff_steps {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (n : ℕ) (s out : State P) :
    runN n s = some out ↔ Steps n s out := by
  induction n generalizing s with
  | zero =>
      constructor
      · intro h
        have hs : s = out := Option.some.inj h
        subst out
        exact Steps.zero s
      · intro h
        cases h
        rfl
  | succ n ih =>
      constructor
      · intro h
        cases hstep : step s with
        | none => simp [runN, hstep] at h
        | some next =>
            have hrun : runN n next = some out := by
              simpa [runN, hstep] using h
            exact Steps.succ hstep ((ih next).mp hrun)
      · intro h
        cases h with
        | succ hstep htail =>
            simp [runN, hstep, (ih _).mpr htail]

def initialState {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (x : List Bool) : State P :=
  { pc := some (entryPC P P.main)
    values := []
    env := [bitsV x]
    frames := [] }

def haltedWith {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (s : State P) (value : V) : Prop :=
  s.pc = none ∧ s.values = [value] ∧ s.frames = []

end RegisterAutomata.PSpace.Lang.Runtime
