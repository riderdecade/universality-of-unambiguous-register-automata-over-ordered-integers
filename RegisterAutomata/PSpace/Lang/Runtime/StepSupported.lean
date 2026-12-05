import RegisterAutomata.PSpace.Lang.Runtime.SupportedRun

namespace RegisterAutomata.PSpace.Lang.Runtime

open RegisterAutomata.PSpace.Machine

/-- The instruction shapes that have finite microcode. -/
def AllowedInstr {F : Type} : Instr F → Prop
  | .pushLit _ | .load _ | .branch _ | .jump _ | .enterLet | .exitLet
  | .call _ _ | .foldInit _ | .foldNext _ | .ret => True
  | .apply .nil 0 | .apply .isNil 1 | .apply .tail 1 | .apply .head 1
  | .apply .cons 2 | .apply .succ 1 | .apply .pred 1 | .apply .isZero 1 => True
  | _ => False

/-- Every instruction of the program has finite microcode. -/
def AllowedProgram {F : Type} [Fintype F] [DecidableEq F] (P : Program F) : Prop :=
  ∀ pc : PC P, AllowedInstr (fetch P pc)

theorem step_supported_pushLit {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {pc : PC P} {values env : List V} {frames : List (Frame P)}
    {nx : State P} {value : V} (hf : fetch P pc = .pushLit value)
    (h : step ({ pc := some pc, values := values, env := env, frames := frames } :
      State P) = some nx) :
    ∃ t, FiniteSupportedStep P
      ({ pc := some pc, values := values, env := env, frames := frames } : State P)
      nx t := by
  cases hadv : advance pc 1 with
  | none => simp [step, hf, hadv] at h
  | some next =>
      simp [step, hf, hadv] at h
      subst h
      exact ⟨_, .pushLit pc next value values env frames hf hadv⟩

theorem step_supported_load {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {pc : PC P} {values env : List V} {frames : List (Frame P)}
    {nx : State P} {i : Nat} (hf : fetch P pc = .load i)
    (h : step ({ pc := some pc, values := values, env := env, frames := frames } :
      State P) = some nx) :
    ∃ t, FiniteSupportedStep P
      ({ pc := some pc, values := values, env := env, frames := frames } : State P)
      nx t := by
  cases hadv : advance pc 1 with
  | none => simp [step, hf, hadv] at h
  | some next =>
      cases hg : env[i]? with
      | none => simp [step, hf, hadv, hg] at h
      | some value =>
          simp [step, hf, hadv, hg] at h
          subst h
          have hlt : i < env.length := (List.getElem?_eq_some_iff.mp hg).1
          have hv : env[i] = value := (List.getElem?_eq_some_iff.mp hg).2
          have hsplit : env = env.take i ++ value :: env.drop (i + 1) := by
            calc env = env.take i ++ env.drop i := (List.take_append_drop i env).symm
              _ = env.take i ++ value :: env.drop (i + 1) := by
                rw [List.drop_eq_getElem_cons hlt, hv]
          have hlen : (env.take i).length = i := by
            simp [List.length_take]; omega
          rw [hsplit]
          rw [← hlen] at hf
          exact ⟨_, .load pc next (env.take i) value (env.drop (i + 1)) values
            frames hf hadv⟩

theorem step_supported_jump {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {pc : PC P} {values env : List V} {frames : List (Frame P)}
    {nx : State P} {off : Nat} (hf : fetch P pc = .jump off)
    (h : step ({ pc := some pc, values := values, env := env, frames := frames } :
      State P) = some nx) :
    ∃ t, FiniteSupportedStep P
      ({ pc := some pc, values := values, env := env, frames := frames } : State P)
      nx t := by
  cases hadv : advance pc off with
  | none => simp [step, hf, hadv] at h
  | some next =>
      simp [step, hf, hadv] at h
      subst h
      exact ⟨_, .jump pc next off values env frames hf hadv⟩

theorem step_supported_enterLet {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {pc : PC P} {values env : List V} {frames : List (Frame P)}
    {nx : State P} (hf : fetch P pc = .enterLet)
    (h : step ({ pc := some pc, values := values, env := env, frames := frames } :
      State P) = some nx) :
    ∃ t, FiniteSupportedStep P
      ({ pc := some pc, values := values, env := env, frames := frames } : State P)
      nx t := by
  cases values with
  | nil => simp [step, hf] at h
  | cons v tail =>
      cases hadv : advance pc 1 with
      | none => simp [step, hf, hadv] at h
      | some next =>
          simp [step, hf, hadv] at h
          subst h
          exact ⟨_, .enterLet pc next v tail env frames hf hadv⟩

theorem step_supported_exitLet {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {pc : PC P} {values env : List V} {frames : List (Frame P)}
    {nx : State P} (hf : fetch P pc = .exitLet)
    (h : step ({ pc := some pc, values := values, env := env, frames := frames } :
      State P) = some nx) :
    ∃ t, FiniteSupportedStep P
      ({ pc := some pc, values := values, env := env, frames := frames } : State P)
      nx t := by
  cases frames with
  | nil => simp [step, hf] at h
  | cons fr rest =>
      cases fr with
      | call r s => simp [step, hf] at h
      | fold i r s => simp [step, hf] at h
      | letE saved =>
          cases hadv : advance pc 1 with
          | none => simp [step, hf, hadv] at h
          | some next =>
              simp [step, hf, hadv] at h
              subst h
              exact ⟨_, .exitLet pc next env saved values rest hf hadv⟩

theorem step_supported_ret {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {pc : PC P} {values env : List V} {frames : List (Frame P)}
    {nx : State P} (hf : fetch P pc = .ret)
    (h : step ({ pc := some pc, values := values, env := env, frames := frames } :
      State P) = some nx) :
    ∃ t, FiniteSupportedStep P
      ({ pc := some pc, values := values, env := env, frames := frames } : State P)
      nx t := by
  cases frames with
  | nil =>
      simp [step, hf] at h
      subst h
      exact ⟨_, .topRet pc values env hf⟩
  | cons fr rest =>
      cases fr with
      | letE s => simp [step, hf] at h
      | fold i r s => simp [step, hf] at h
      | call returnPC saved =>
          simp [step, hf] at h
          subst h
          exact ⟨_, .ret pc returnPC env saved values rest hf⟩

theorem step_supported_branch {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {pc : PC P} {values env : List V} {frames : List (Frame P)}
    {nx : State P} {off : Nat} (hf : fetch P pc = .branch off)
    (h : step ({ pc := some pc, values := values, env := env, frames := frames } :
      State P) = some nx) :
    ∃ t, FiniteSupportedStep P
      ({ pc := some pc, values := values, env := env, frames := frames } : State P)
      nx t := by
  cases values with
  | nil => simp [step, hf] at h
  | cons v rest =>
      cases v with
      | list xs => simp [step, hf] at h
      | nat n =>
          cases n with
          | zero =>
              cases hadv : advance pc off with
              | none => simp [step, hf, hadv] at h
              | some next =>
                  simp [step, hf, hadv] at h
                  subst h
                  exact ⟨_, .branch pc next off false rest env frames hf (by simpa using hadv)⟩
          | succ m =>
              cases m with
              | zero =>
                  cases hadv : advance pc 1 with
                  | none => simp [step, hf, hadv] at h
                  | some next =>
                      simp [step, hf, hadv] at h
                      subst h
                      exact ⟨_, .branch pc next off true rest env frames hf
                        (by simpa using hadv)⟩
              | succ k => simp [step, hf] at h

theorem step_supported_call {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {pc : PC P} {values env : List V} {frames : List (Frame P)}
    {nx : State P} {fn : F} {arity : Nat} (hf : fetch P pc = .call fn arity)
    (h : step ({ pc := some pc, values := values, env := env, frames := frames } :
      State P) = some nx) :
    ∃ t, FiniteSupportedStep P
      ({ pc := some pc, values := values, env := env, frames := frames } : State P)
      nx t := by
  by_cases hle : arity ≤ values.length
  · cases hadv : advance pc 1 with
    | none => simp [step, hf, takeArgs, hle, hadv] at h
    | some returnPC =>
        simp [step, hf, takeArgs, hle, hadv] at h
        obtain ⟨harity, hnx⟩ := h
        have hlen : (values.take arity).length = arity := by
          simp [List.length_take]; omega
        have hv : values = (values.take arity).reverse.reverse ++ values.drop arity := by
          rw [List.reverse_reverse, List.take_append_drop]
        subst hnx
        have key := FiniteSupportedStep.call pc returnPC fn arity
          (values.take arity).reverse (values.drop arity) env frames
          (by simpa using hlen) hf hadv harity
        rw [← hv] at key
        exact ⟨_, key⟩
  · simp [step, hf, takeArgs, hle] at h

theorem step_supported_foldInit {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {pc : PC P} {values env : List V} {frames : List (Frame P)}
    {nx : State P} {e : Nat} (hf : fetch P pc = .foldInit e)
    (h : step ({ pc := some pc, values := values, env := env, frames := frames } :
      State P) = some nx) :
    ∃ t, FiniteSupportedStep P
      ({ pc := some pc, values := values, env := env, frames := frames } : State P)
      nx t := by
  cases values with
  | nil => simp [step, hf] at h
  | cons init rest1 =>
      cases rest1 with
      | nil => simp [step, hf] at h
      | cons v rest =>
          cases v with
          | list xs => simp [step, hf] at h
          | nat count =>
              cases count with
              | zero =>
                  cases hadv : advance pc e with
                  | none => simp [step, hf, hadv] at h
                  | some next =>
                      simp [step, hf, hadv] at h
                      subst h
                      exact ⟨_, .foldInitZero pc next e init rest env frames hf hadv⟩
              | succ c =>
                  cases hadv : advance pc 1 with
                  | none => simp [step, hf, hadv] at h
                  | some next =>
                      simp [step, hf, hadv] at h
                      subst h
                      exact ⟨_, .foldInitPos pc next e c init rest env frames hf hadv⟩

theorem step_supported_foldNext {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {pc : PC P} {values env : List V} {frames : List (Frame P)}
    {nx : State P} {b : Nat} (hf : fetch P pc = .foldNext b)
    (h : step ({ pc := some pc, values := values, env := env, frames := frames } :
      State P) = some nx) :
    ∃ t, FiniteSupportedStep P
      ({ pc := some pc, values := values, env := env, frames := frames } : State P)
      nx t := by
  cases values with
  | nil => simp [step, hf] at h
  | cons result rest =>
      cases frames with
      | nil => simp [step, hf] at h
      | cons fr fs =>
          cases fr with
          | call r s => simp [step, hf] at h
          | letE s => simp [step, hf] at h
          | fold index remaining saved =>
              cases remaining with
              | zero => simp [step, hf] at h
              | succ r1 =>
                  cases r1 with
                  | zero =>
                      cases hadv : advance pc 1 with
                      | none => simp [step, hf, hadv] at h
                      | some next =>
                          simp [step, hf, hadv] at h
                          subst h
                          exact ⟨_, .foldNextFinal pc next b env result rest index saved
                            fs hf hadv⟩
                  | succ r =>
                      cases hret : retreat pc b with
                      | none => simp [step, hf, hret] at h
                      | some next =>
                          simp [step, hf, hret] at h
                          subst h
                          exact ⟨_, .foldNextIter pc next b env result rest index r saved
                            fs hf hret⟩

theorem step_supported_applyNil {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {pc : PC P} {values env : List V} {frames : List (Frame P)}
    {nx : State P} (hf : fetch P pc = .apply .nil 0)
    (h : step ({ pc := some pc, values := values, env := env, frames := frames } :
      State P) = some nx) :
    ∃ t, FiniteSupportedStep P
      ({ pc := some pc, values := values, env := env, frames := frames } : State P)
      nx t := by
  cases hadv : advance pc 1 with
  | none => simp [step, hf, takeArgs, evalOp, hadv] at h
  | some next =>
      simp [step, hf, takeArgs, evalOp, hadv] at h
      subst h
      exact ⟨_, .applyNil pc next values env frames hf hadv⟩

theorem step_supported_applyIsNil {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {pc : PC P} {values env : List V} {frames : List (Frame P)}
    {nx : State P} (hf : fetch P pc = .apply .isNil 1)
    (h : step ({ pc := some pc, values := values, env := env, frames := frames } :
      State P) = some nx) :
    ∃ t, FiniteSupportedStep P
      ({ pc := some pc, values := values, env := env, frames := frames } : State P)
      nx t := by
  cases values with
  | nil => simp [step, hf, takeArgs] at h
  | cons v rest =>
      cases v with
      | nat n => simp [step, hf, takeArgs, evalOp] at h
      | list xs =>
          cases hadv : advance pc 1 with
          | none => simp [step, hf, takeArgs, evalOp, hadv] at h
          | some next =>
              simp [step, hf, takeArgs, evalOp, hadv] at h
              subst h
              have key := FiniteSupportedStep.applyIsNil pc next xs rest env frames hf hadv
              have hxs : (xs.isEmpty = true) = (xs = []) := by
                simp [List.isEmpty_iff]
              simp only [hxs] at key
              exact ⟨_, key⟩

theorem step_supported_applyTail {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {pc : PC P} {values env : List V} {frames : List (Frame P)}
    {nx : State P} (hf : fetch P pc = .apply .tail 1)
    (h : step ({ pc := some pc, values := values, env := env, frames := frames } :
      State P) = some nx) :
    ∃ t, FiniteSupportedStep P
      ({ pc := some pc, values := values, env := env, frames := frames } : State P)
      nx t := by
  cases values with
  | nil => simp [step, hf, takeArgs] at h
  | cons v rest =>
      cases v with
      | nat n => simp [step, hf, takeArgs, evalOp] at h
      | list xs =>
          cases hadv : advance pc 1 with
          | none => simp [step, hf, takeArgs, evalOp, hadv] at h
          | some next =>
              simp [step, hf, takeArgs, evalOp, hadv] at h
              subst h
              cases xs with
              | nil => exact ⟨_, .applyTailEmpty pc next rest env frames hf hadv⟩
              | cons a xs => exact ⟨_, .applyTailNonempty pc next a xs rest env frames hf hadv⟩

theorem step_supported_applyHead {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {pc : PC P} {values env : List V} {frames : List (Frame P)}
    {nx : State P} (hf : fetch P pc = .apply .head 1)
    (h : step ({ pc := some pc, values := values, env := env, frames := frames } :
      State P) = some nx) :
    ∃ t, FiniteSupportedStep P
      ({ pc := some pc, values := values, env := env, frames := frames } : State P)
      nx t := by
  cases values with
  | nil => simp [step, hf, takeArgs] at h
  | cons v rest =>
      cases v with
      | nat n => simp [step, hf, takeArgs, evalOp] at h
      | list xs =>
          cases xs with
          | nil => simp [step, hf, takeArgs, evalOp] at h
          | cons a xs =>
              cases hadv : advance pc 1 with
              | none => simp [step, hf, takeArgs, evalOp, hadv] at h
              | some next =>
                  simp [step, hf, takeArgs, evalOp, hadv] at h
                  subst h
                  exact ⟨_, .applyHead pc next a xs rest env frames hf hadv⟩

theorem step_supported_applyCons {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {pc : PC P} {values env : List V} {frames : List (Frame P)}
    {nx : State P} (hf : fetch P pc = .apply .cons 2)
    (h : step ({ pc := some pc, values := values, env := env, frames := frames } :
      State P) = some nx) :
    ∃ t, FiniteSupportedStep P
      ({ pc := some pc, values := values, env := env, frames := frames } : State P)
      nx t := by
  cases values with
  | nil => simp [step, hf, takeArgs] at h
  | cons x rest1 =>
      cases rest1 with
      | nil => simp [step, hf, takeArgs] at h
      | cons y rest =>
          cases x with
          | nat n => simp [step, hf, takeArgs, evalOp] at h
          | list xs =>
              cases hadv : advance pc 1 with
              | none => simp [step, hf, takeArgs, evalOp, hadv] at h
              | some next =>
                  simp [step, hf, takeArgs, evalOp, hadv] at h
                  subst h
                  exact ⟨_, .applyCons pc next y xs rest env frames hf hadv⟩

theorem step_supported_applySucc {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {pc : PC P} {values env : List V} {frames : List (Frame P)}
    {nx : State P} (hf : fetch P pc = .apply .succ 1)
    (h : step ({ pc := some pc, values := values, env := env, frames := frames } :
      State P) = some nx) :
    ∃ t, FiniteSupportedStep P
      ({ pc := some pc, values := values, env := env, frames := frames } : State P)
      nx t := by
  cases values with
  | nil => simp [step, hf, takeArgs] at h
  | cons v rest =>
      cases v with
      | list xs => simp [step, hf, takeArgs, evalOp] at h
      | nat n =>
          cases hadv : advance pc 1 with
          | none => simp [step, hf, takeArgs, evalOp, hadv] at h
          | some next =>
              simp [step, hf, takeArgs, evalOp, hadv] at h
              subst h
              exact ⟨_, .applySucc pc next n rest env frames hf hadv⟩

theorem step_supported_applyPred {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {pc : PC P} {values env : List V} {frames : List (Frame P)}
    {nx : State P} (hf : fetch P pc = .apply .pred 1)
    (h : step ({ pc := some pc, values := values, env := env, frames := frames } :
      State P) = some nx) :
    ∃ t, FiniteSupportedStep P
      ({ pc := some pc, values := values, env := env, frames := frames } : State P)
      nx t := by
  cases values with
  | nil => simp [step, hf, takeArgs] at h
  | cons v rest =>
      cases v with
      | list xs => simp [step, hf, takeArgs, evalOp] at h
      | nat n =>
          cases hadv : advance pc 1 with
          | none => simp [step, hf, takeArgs, evalOp, hadv] at h
          | some next =>
              simp [step, hf, takeArgs, evalOp, hadv] at h
              subst h
              cases n with
              | zero => exact ⟨_, .applyPredZero pc next rest env frames hf hadv⟩
              | succ m => exact ⟨_, .applyPredSucc pc next m rest env frames hf hadv⟩

theorem step_supported_applyIsZero {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {pc : PC P} {values env : List V} {frames : List (Frame P)}
    {nx : State P} (hf : fetch P pc = .apply .isZero 1)
    (h : step ({ pc := some pc, values := values, env := env, frames := frames } :
      State P) = some nx) :
    ∃ t, FiniteSupportedStep P
      ({ pc := some pc, values := values, env := env, frames := frames } : State P)
      nx t := by
  cases values with
  | nil => simp [step, hf, takeArgs] at h
  | cons v rest =>
      cases v with
      | list xs => simp [step, hf, takeArgs, evalOp] at h
      | nat n =>
          cases hadv : advance pc 1 with
          | none => simp [step, hf, takeArgs, evalOp, hadv] at h
          | some next =>
              simp [step, hf, takeArgs, evalOp, hadv] at h
              subst h
              cases n with
              | zero => exact ⟨_, .applyIsZeroZero pc next rest env frames hf hadv⟩
              | succ m => exact ⟨_, .applyIsZeroPos pc next m rest env frames hf hadv⟩

/-- Every successful abstract step at an allowed instruction is a finite macro. -/
theorem step_supported {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {pc : PC P} {values env : List V} {frames : List (Frame P)}
    {nx : State P} (hok : AllowedInstr (fetch P pc))
    (h : step ({ pc := some pc, values := values, env := env, frames := frames } :
      State P) = some nx) :
    ∃ t, FiniteSupportedStep P
      ({ pc := some pc, values := values, env := env, frames := frames } : State P)
      nx t := by
  cases hf : fetch P pc with
  | pushLit v => exact step_supported_pushLit hf h
  | load i => exact step_supported_load hf h
  | branch o => exact step_supported_branch hf h
  | jump o => exact step_supported_jump hf h
  | enterLet => exact step_supported_enterLet hf h
  | exitLet => exact step_supported_exitLet hf h
  | call fn a => exact step_supported_call hf h
  | foldInit e => exact step_supported_foldInit hf h
  | foldNext b => exact step_supported_foldNext hf h
  | ret => exact step_supported_ret hf h
  | apply o a =>
      rw [hf] at hok
      cases o with
      | nil =>
          cases a with
          | zero => exact step_supported_applyNil hf h
          | succ k => simp [AllowedInstr] at hok
      | isNil =>
          cases a with
          | zero => simp [AllowedInstr] at hok
          | succ k =>
              cases k with
              | zero => exact step_supported_applyIsNil hf h
              | succ j => simp [AllowedInstr] at hok
      | tail =>
          cases a with
          | zero => simp [AllowedInstr] at hok
          | succ k =>
              cases k with
              | zero => exact step_supported_applyTail hf h
              | succ j => simp [AllowedInstr] at hok
      | head =>
          cases a with
          | zero => simp [AllowedInstr] at hok
          | succ k =>
              cases k with
              | zero => exact step_supported_applyHead hf h
              | succ j => simp [AllowedInstr] at hok
      | cons =>
          cases a with
          | zero => simp [AllowedInstr] at hok
          | succ k =>
              cases k with
              | zero => simp [AllowedInstr] at hok
              | succ j =>
                  cases j with
                  | zero => exact step_supported_applyCons hf h
                  | succ i => simp [AllowedInstr] at hok
      | succ =>
          cases a with
          | zero => simp [AllowedInstr] at hok
          | succ k =>
              cases k with
              | zero => exact step_supported_applySucc hf h
              | succ j => simp [AllowedInstr] at hok
      | pred =>
          cases a with
          | zero => simp [AllowedInstr] at hok
          | succ k =>
              cases k with
              | zero => exact step_supported_applyPred hf h
              | succ j => simp [AllowedInstr] at hok
      | isZero =>
          cases a with
          | zero => simp [AllowedInstr] at hok
          | succ k =>
              cases k with
              | zero => exact step_supported_applyIsZero hf h
              | succ j => simp [AllowedInstr] at hok
      | add => simp [AllowedInstr] at hok
      | sub => simp [AllowedInstr] at hok
      | mul => simp [AllowedInstr] at hok
      | div => simp [AllowedInstr] at hok
      | mod => simp [AllowedInstr] at hok
      | eq => simp [AllowedInstr] at hok
      | lt => simp [AllowedInstr] at hok
      | length => simp [AllowedInstr] at hok
      | nth => simp [AllowedInstr] at hok
      | append => simp [AllowedInstr] at hok

theorem SupportedRun.end_size {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {cap t : Nat} {a b : State P}
    (h : SupportedRun P cap t a b) : b.logicalSize ≤ cap := by
  induction h with
  | zero size => exact size
  | step _ _ _ ih => exact ih

/-- A capped abstract run of a program with only allowed instructions is a
supported run, whose macro time is at most `2000 * cap` per abstract step. -/
theorem StepsWithin.toSupportedRun {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (hP : AllowedProgram P) {cap n : Nat} {a b : State P}
    (h : StepsWithin cap n a b) :
    ∃ t, SupportedRun P cap t a b ∧ t ≤ 2000 * cap * n := by
  induction h with
  | zero size => exact ⟨0, SupportedRun.zero size, by simp⟩
  | @succ n s next out size hstep tail ih =>
      obtain ⟨t2, hrun, ht2⟩ := ih
      obtain ⟨pc, values, env, frames⟩ := s
      cases pc with
      | none => simp [step] at hstep
      | some pc =>
          obtain ⟨t1, hs⟩ := step_supported (hP pc) hstep
          have hnext := hrun.start_size
          have h1 := hs.time_le
          refine ⟨t1 + t2, SupportedRun.step size hs hrun, ?_⟩
          rw [Nat.mul_succ]
          have : t1 ≤ 2000 * cap := by omega
          omega

/-- A halted state has no successor. -/
theorem step_of_pc_none {F : Type} [Fintype F] [DecidableEq F] {P : Program F}
    {s : State P} (h : s.pc = none) : step s = none := by
  obtain ⟨pc, values, env, frames⟩ := s
  simp only at h
  subst h
  simp [step]

/-- The abstract machine is deterministic: two runs to the same halted state
have the same length. -/
theorem Steps.det_end {F : Type} [Fintype F] [DecidableEq F] {P : Program F}
    {n m : Nat} {a b : State P} (hb : b.pc = none)
    (h1 : Steps n a b) (h2 : Steps m a b) : n = m := by
  induction h1 generalizing m with
  | zero s =>
      cases h2 with
      | zero _ => rfl
      | succ head tail => rw [step_of_pc_none hb] at head; simp at head
  | succ head tail ih =>
      cases h2 with
      | zero _ => rw [step_of_pc_none hb] at head; simp at head
      | succ head2 tail2 =>
          rw [head] at head2
          have := Option.some.inj head2
          subst this
          exact congrArg Nat.succ (ih hb tail2)

end RegisterAutomata.PSpace.Lang.Runtime
