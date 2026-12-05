import RegisterAutomata.PSpace.Lang.Runtime.SimulationTime

namespace RegisterAutomata.PSpace.Lang.Runtime

/-! Logical-space accounting for abstract VM traces.  The program counter is
finite for a fixed program and is charged one cell; saved environments and
fold counters are charged by the same ledger used by `SourceEval`. -/

def Frame.logicalSize {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} : Frame P → Nat
  | .call _ savedEnv => savedFrameSize savedEnv
  | .letE savedEnv => savedFrameSize savedEnv
  | .fold index remaining savedEnv => foldFrameSize savedEnv index remaining

def framesSize {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (frames : List (Frame P)) : Nat :=
  (frames.map Frame.logicalSize).sum

def State.logicalSize {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (s : State P) : Nat :=
  valuesSize s.values + frameSize s.env + framesSize s.frames + 1

def contextSize {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (base : List V) (frames : List (Frame P)) : Nat :=
  valuesSize base + framesSize frames

@[simp] theorem valuesSize_nil : valuesSize [] = 0 := rfl

@[simp] theorem valuesSize_cons (v : V) (vs : List V) :
    valuesSize (v :: vs) = V.size v + valuesSize vs := by
  simp [valuesSize]

theorem valuesSize_append (xs ys : List V) :
    valuesSize (xs ++ ys) = valuesSize xs + valuesSize ys := by
  simp [valuesSize, List.map_append, List.sum_append]

theorem valuesSize_reverse (xs : List V) :
    valuesSize xs.reverse = valuesSize xs := by
  simp [valuesSize]

@[simp] theorem framesSize_nil {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} : framesSize ([] : List (Frame P)) = 0 := rfl

@[simp] theorem framesSize_cons {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (frame : Frame P) (frames : List (Frame P)) :
    framesSize (frame :: frames) = frame.logicalSize + framesSize frames := by
  simp [framesSize]

theorem framesSize_append {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (xs ys : List (Frame P)) :
    framesSize (xs ++ ys) = framesSize xs + framesSize ys := by
  simp [framesSize, List.map_append, List.sum_append]

@[simp] theorem Frame.logicalSize_call {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (returnPC : PC P) (savedEnv : List V) :
    (Frame.call returnPC savedEnv : Frame P).logicalSize = savedFrameSize savedEnv := rfl

@[simp] theorem Frame.logicalSize_letE {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (savedEnv : List V) :
    (Frame.letE savedEnv : Frame P).logicalSize = savedFrameSize savedEnv := rfl

@[simp] theorem Frame.logicalSize_fold {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (index remaining : Nat) (savedEnv : List V) :
    (Frame.fold index remaining savedEnv : Frame P).logicalSize =
      foldFrameSize savedEnv index remaining := rfl

@[simp] theorem State.logicalSize_mk {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (pc : Option (PC P)) (values env : List V)
    (frames : List (Frame P)) :
    State.logicalSize (⟨pc, values, env, frames⟩ : State P) =
      valuesSize values + frameSize env + framesSize frames + 1 := rfl

@[simp] theorem contextSize_nil {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} : contextSize (P := P) [] [] = 0 := rfl

/-- Every state on the trace, including both endpoints, respects `cap`. -/
inductive StepsWithin {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (cap : Nat) : Nat → State P → State P → Prop
  | zero {s : State P} (size : s.logicalSize ≤ cap) : StepsWithin cap 0 s s
  | succ {n : Nat} {s next out : State P}
      (size : s.logicalSize ≤ cap)
      (head : step s = some next)
      (tail : StepsWithin cap n next out) :
      StepsWithin cap (n + 1) s out

namespace StepsWithin

theorem toSteps {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {cap n : Nat} {s out : State P}
    (h : StepsWithin cap n s out) : Steps n s out := by
  induction h with
  | zero _ => exact Steps.zero _
  | succ _ head _ ih => exact Steps.succ head ih

theorem mono {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {small large n : Nat} {s out : State P}
    (hcap : small ≤ large) (h : StepsWithin small n s out) :
    StepsWithin large n s out := by
  induction h with
  | zero hsize => exact StepsWithin.zero (hsize.trans hcap)
  | succ hsize head tail ih =>
      exact StepsWithin.succ (hsize.trans hcap) head ih

theorem trans {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {cap n m : Nat} {a b c : State P}
    (hab : StepsWithin cap n a b) (hbc : StepsWithin cap m b c) :
    StepsWithin cap (n + m) a c := by
  induction hab with
  | zero _ => simpa using hbc
  | succ hsize head tail ih =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        StepsWithin.succ hsize head (ih hbc)

end StepsWithin

private theorem step_of_steps_one {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {s out : State P} (h : Steps 1 s out) :
    step s = some out := by
  cases h with
  | succ head tail =>
      cases tail
      exact head

theorem simulate_var_within {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {env base : List V} {frames : List (Frame P)}
    {i : Nat} {v : V} (hget : env[i]? = some v)
    (sl : Slice P f (compileExpr (.var i))) :
    StepsWithin
      (contextSize base frames + 2 * (max (frameSize env) (V.size v) + 1)) 1
      { pc := some sl.startPC, values := base, env := env, frames := frames }
      { pc := some sl.exitPC, values := v :: base, env := env, frames := frames } := by
  have hstep := step_of_steps_one
    (simulate_var (values := base) (frames := frames) (SourceEval.var hget) sl)
  apply StepsWithin.succ
  · simp [State.logicalSize, contextSize]
    omega
  · exact hstep
  · apply StepsWithin.zero
    simp [State.logicalSize, contextSize]
    omega

theorem simulate_lit_within {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {env base : List V} {frames : List (Frame P)}
    {v : V} (sl : Slice P f (compileExpr (.lit v))) :
    StepsWithin
      (contextSize base frames + 2 * (max (frameSize env) (V.size v) + 1)) 1
      { pc := some sl.startPC, values := base, env := env, frames := frames }
      { pc := some sl.exitPC, values := v :: base, env := env, frames := frames } := by
  have hstep := step_of_steps_one
    (simulate_lit (P := P) (env := env) (values := base) (frames := frames)
      SourceEval.lit sl)
  apply StepsWithin.succ
  · simp [State.logicalSize, contextSize]
    omega
  · exact hstep
  · apply StepsWithin.zero
    simp [State.logicalSize, contextSize]
    omega

theorem simulate_exprs_nil_within {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {env base : List V} {frames : List (Frame P)}
    (sl : Slice P f (compileExprs [])) :
    StepsWithin (contextSize base frames + 2 * (frameSize env + 1)) 0
      { pc := some sl.startPC, values := base, env := env, frames := frames }
      { pc := some sl.exitPC, values := base, env := env, frames := frames } := by
  have hpc : sl.startPC = sl.exitPC := by
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Fin.ext
      simp [Slice.startPC, Slice.exitPC]
  rw [← hpc]
  apply StepsWithin.zero
  simp [State.logicalSize, contextSize]
  omega

def EvalSpaceSim {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (env : List V) (e : Expr F) (v : V) (sp : Nat) : Prop :=
  ∀ (f : F) (base : List V) (frames : List (Frame P))
    (sl : Slice P f (compileExpr e)),
    ∃ n, StepsWithin (contextSize base frames + 4 * (sp + 1)) n
      { pc := some sl.startPC, values := base, env := env, frames := frames }
      { pc := some sl.exitPC, values := v :: base, env := env, frames := frames }

def ListSpaceSim {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (env : List V) (es : List (Expr F))
    (vs : List V) (sp : Nat) : Prop :=
  ∀ (f : F) (base : List V) (frames : List (Frame P))
    (sl : Slice P f (compileExprs es)),
    ∃ n, StepsWithin (contextSize base frames + 4 * (sp + 1)) n
      { pc := some sl.startPC, values := base, env := env, frames := frames }
      { pc := some sl.exitPC, values := vs.reverse ++ base,
        env := env, frames := frames }

def FoldSpaceSim {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (env : List V) (body : Expr F)
    (index remaining : Nat) (acc out : V) (sp : Nat) : Prop :=
  ∀ (f : F) (count init : Expr F) (ctx : FoldContext P f count init body),
    ctx.env = env →
    ∃ n, StepsWithin (contextSize ctx.base ctx.frames + 4 * (sp + 1)) n
      (ctx.state index remaining acc) (ctx.done out)

private theorem space_pc_eq {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {a b : Fin (functionCode P f).length}
    (h : a.val = b.val) : (⟨f, a⟩ : PC P) = ⟨f, b⟩ := by
  apply Sigma.ext
  · rfl
  · exact heq_of_eq (Fin.ext h)

private theorem space_exprs_head_start {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {e : Expr F} {es : List (Expr F)}
    (sl : Slice P f (compileExprs (e :: es))) :
    (exprsHeadSlice sl).startPC = sl.startPC := by
  apply space_pc_eq
  simp [exprsHeadSlice, Slice.sub]

private theorem space_exprs_adjacent {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {e : Expr F} {es : List (Expr F)}
    (sl : Slice P f (compileExprs (e :: es))) :
    (exprsHeadSlice sl).exitPC = (exprsTailSlice sl).startPC := by
  apply space_pc_eq
  simp [exprsHeadSlice, exprsTailSlice, Slice.sub]

private theorem space_exprs_tail_exit {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {e : Expr F} {es : List (Expr F)}
    (sl : Slice P f (compileExprs (e :: es))) :
    (exprsTailSlice sl).exitPC = sl.exitPC := by
  apply space_pc_eq
  simp [exprsTailSlice, Slice.sub]

private theorem space_op_args_start {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {o : Op} {args : List (Expr F)}
    (sl : Slice P f (compileExpr (.op o args))) :
    (opArgsSlice sl).startPC = sl.startPC := by
  apply space_pc_eq
  simp [opArgsSlice, Slice.sub]

private theorem space_op_adjacent {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {o : Op} {args : List (Expr F)}
    (sl : Slice P f (compileExpr (.op o args))) :
    (opArgsSlice sl).exitPC = (opApplySlice sl).startPC := by
  apply space_pc_eq
  simp [opArgsSlice, opApplySlice, Slice.sub]

private theorem space_op_exit {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {o : Op} {args : List (Expr F)}
    (sl : Slice P f (compileExpr (.op o args))) :
    (opApplySlice sl).exitPC = sl.exitPC := by
  apply space_pc_eq
  simp [opApplySlice, Slice.sub, compileExpr]

private theorem evalSpace_var {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {i : Nat} {v : V}
    (hget : env[i]? = some v) :
    EvalSpaceSim P env (.var i) v (max (frameSize env) (V.size v)) := by
  intro f base frames sl
  refine ⟨1, StepsWithin.mono ?_ (simulate_var_within hget sl)⟩
  omega

private theorem evalSpace_lit {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {v : V} :
    EvalSpaceSim P env (.lit v) v (max (frameSize env) (V.size v)) := by
  intro f base frames sl
  refine ⟨1, StepsWithin.mono ?_ (simulate_lit_within sl)⟩
  omega

private theorem listSpace_nil {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} : ListSpaceSim P env [] [] (frameSize env) := by
  intro f base frames sl
  refine ⟨0, StepsWithin.mono ?_ (simulate_exprs_nil_within sl)⟩
  omega

theorem listSpace_cons {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {e : Expr F} {es : List (Expr F)}
    {v : V} {vs : List V} {se ss : Nat}
    (ihhead : EvalSpaceSim P env e v se)
    (ihtail : ListSpaceSim P env es vs ss) :
    ListSpaceSim P env (e :: es) (v :: vs)
      (max se (max (ss + V.size v)
        (frameSize env + V.size v + valuesSize vs))) := by
  intro f base frames sl
  obtain ⟨nh, hh⟩ := ihhead f base frames (exprsHeadSlice sl)
  obtain ⟨nt, ht⟩ := ihtail f (v :: base) frames (exprsTailSlice sl)
  let cap := contextSize base frames + 4 *
    (max se (max (ss + V.size v)
      (frameSize env + V.size v + valuesSize vs)) + 1)
  have hh' : StepsWithin cap nh _ _ := StepsWithin.mono (by
    dsimp [cap]
    omega) hh
  have ht' : StepsWithin cap nt _ _ := StepsWithin.mono (by
    dsimp [cap]
    simp [contextSize]
    omega) ht
  rw [space_exprs_head_start sl] at hh'
  rw [← space_exprs_adjacent sl] at ht'
  have hall := StepsWithin.trans hh' ht'
  rw [space_exprs_tail_exit sl] at hall
  refine ⟨nh + nt, ?_⟩
  simpa [cap] using hall

theorem evalSpace_op {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {o : Op} {args : List (Expr F)}
    {values : List V} {v : V} {t sp : Nat}
    (hargs : SourceEvalList P env args values t sp)
    (hop : evalOp o values = some v)
    (ihargs : ListSpaceSim P env args values sp) :
    EvalSpaceSim P env (.op o args) v
      (max sp (frameSize env + valuesSize values + V.size v)) := by
  intro f base frames sl
  obtain ⟨n, hs⟩ := ihargs f base frames (opArgsSlice sl)
  let outSp := max sp (frameSize env + valuesSize values + V.size v)
  let cap := contextSize base frames + 4 * (outSp + 1)
  have hs' : StepsWithin cap n _ _ := StepsWithin.mono (by
    dsimp [cap, outSp]
    omega) hs
  rw [space_op_args_start sl] at hs'
  have hlen : args.length = values.length := SourceEvalList.length_eq hargs
  have hfetch : fetch P (opApplySlice sl).startPC = .apply o args.length := by
    simpa using (opApplySlice sl).fetch_start
  have hadvance : advance (opApplySlice sl).startPC 1 =
      some (opApplySlice sl).exitPC := by
    simpa using (opApplySlice sl).advance_start_length
  have hstep : step
      { pc := some (opApplySlice sl).startPC,
        values := values.reverse ++ base, env := env, frames := frames } =
      some (⟨some (opApplySlice sl).exitPC, v :: base, env, frames⟩ : State P) := by
    simp [step, hfetch, hlen, takeArgs_reverse_append, hop, hadvance]
  have happly : StepsWithin cap 1
      { pc := some (opApplySlice sl).startPC,
        values := values.reverse ++ base, env := env, frames := frames }
      { pc := some (opApplySlice sl).exitPC,
        values := v :: base, env := env, frames := frames } := by
    apply StepsWithin.succ
    · dsimp [cap, outSp]
      simp [contextSize, valuesSize_append, valuesSize_reverse]
      omega
    · exact hstep
    · apply StepsWithin.zero
      dsimp [cap, outSp]
      simp [contextSize]
      omega
  rw [← space_op_adjacent sl] at happly
  have hall := StepsWithin.trans hs' happly
  rw [space_op_exit sl] at hall
  exact ⟨n + 1, by simpa [cap, outSp] using hall⟩

private theorem space_ite_cond_start {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {c yes no : Expr F}
    (sl : Slice P f (compileExpr (.ite c yes no))) :
    (iteCondSlice sl).startPC = sl.startPC := by
  apply space_pc_eq
  simp [iteCondSlice, Slice.sub]

private theorem space_ite_cond_branch {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {c yes no : Expr F}
    (sl : Slice P f (compileExpr (.ite c yes no))) :
    (iteCondSlice sl).exitPC = (iteBranchSlice sl).startPC := by
  apply space_pc_eq
  simp [iteCondSlice, iteBranchSlice, Slice.sub]

private theorem space_ite_branch_yes {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {c yes no : Expr F}
    (sl : Slice P f (compileExpr (.ite c yes no))) :
    (iteBranchSlice sl).exitPC = (iteYesSlice sl).startPC := by
  apply space_pc_eq
  simp [iteBranchSlice, iteYesSlice, Slice.sub]

private theorem space_ite_yes_jump {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {c yes no : Expr F}
    (sl : Slice P f (compileExpr (.ite c yes no))) :
    (iteYesSlice sl).exitPC = (iteJumpSlice sl).startPC := by
  apply space_pc_eq
  simp [iteYesSlice, iteJumpSlice, Slice.sub]

private theorem space_ite_no_exit {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {c yes no : Expr F}
    (sl : Slice P f (compileExpr (.ite c yes no))) :
    (iteNoSlice sl).exitPC = sl.exitPC := by
  apply space_pc_eq
  simp [iteNoSlice, Slice.sub, compileExpr]

private theorem space_ite_false_advance {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {c yes no : Expr F}
    (sl : Slice P f (compileExpr (.ite c yes no))) :
    advance (iteBranchSlice sl).startPC ((compileExpr yes).length + 2) =
      some (iteNoSlice sl).startPC := by
  have hpost : 0 < sl.postCode.length := by
    cases hp : sl.postCode with
    | nil => exact (sl.postCode_ne hp).elim
    | cons _ _ => simp
  (simp [advance, iteBranchSlice, iteNoSlice, Slice.startPC, Slice.sub,
    sl.eq_code, compileExpr, List.append_assoc]; omega)

private theorem space_ite_jump_advance {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {c yes no : Expr F}
    (sl : Slice P f (compileExpr (.ite c yes no))) :
    advance (iteJumpSlice sl).startPC ((compileExpr no).length + 1) =
      some sl.exitPC := by
  have hpost : 0 < sl.postCode.length := by
    cases hp : sl.postCode with
    | nil => exact (sl.postCode_ne hp).elim
    | cons _ _ => simp
  (simp [advance, iteJumpSlice, Slice.startPC, Slice.exitPC, Slice.sub,
    sl.eq_code, compileExpr, List.append_assoc]; omega)

theorem evalSpace_iteTrue {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {c yes no : Expr F} {v : V}
    {tc sc ty sy : Nat}
    (hc : SourceEval P env c (.nat 1) tc sc)
    (hy : SourceEval P env yes v ty sy)
    (ihc : EvalSpaceSim P env c (.nat 1) sc)
    (ihy : EvalSpaceSim P env yes v sy) :
    EvalSpaceSim P env (.ite c yes no) v
      (max sc (max sy (max (frameSize env) (V.size v)))) := by
  intro f base frames sl
  obtain ⟨nc, hc'⟩ := ihc f base frames (iteCondSlice sl)
  obtain ⟨ny, hy'⟩ := ihy f base frames (iteYesSlice sl)
  let outSp := max sc (max sy (max (frameSize env) (V.size v)))
  let cap := contextSize base frames + 4 * (outSp + 1)
  have hc'' : StepsWithin cap nc _ _ := StepsWithin.mono (by
    dsimp [cap, outSp]
    omega) hc'
  have hy'' : StepsWithin cap ny _ _ := StepsWithin.mono (by
    dsimp [cap, outSp]
    omega) hy'
  rw [space_ite_cond_start sl] at hc''
  have hfetchB : fetch P (iteBranchSlice sl).startPC =
      .branch ((compileExpr yes).length + 2) := by
    simpa using (iteBranchSlice sl).fetch_start
  have hadvanceB : advance (iteBranchSlice sl).startPC 1 =
      some (iteBranchSlice sl).exitPC := by
    simpa using (iteBranchSlice sl).advance_start_length
  have hstepB : step
      { pc := some (iteBranchSlice sl).startPC,
        values := V.nat 1 :: base, env := env, frames := frames } =
      some (⟨some (iteBranchSlice sl).exitPC, base, env, frames⟩ : State P) := by
    simp [step, hfetchB, hadvanceB]
  have hlowerC := SourceEval.space_lower hc
  have hb : StepsWithin cap 1
      (⟨some (iteBranchSlice sl).startPC, V.nat 1 :: base, env, frames⟩ : State P)
      (⟨some (iteBranchSlice sl).exitPC, base, env, frames⟩ : State P) := by
    apply StepsWithin.succ
    · dsimp [cap, outSp]
      simp [contextSize]
      omega
    · exact hstepB
    · apply StepsWithin.zero
      dsimp [cap, outSp]
      simp [contextSize]
      omega
  rw [← space_ite_cond_branch sl] at hb
  rw [← space_ite_branch_yes sl] at hy''
  have hfetchJ : fetch P (iteJumpSlice sl).startPC =
      .jump ((compileExpr no).length + 1) := by
    simpa using (iteJumpSlice sl).fetch_start
  have hstepJ : step
      { pc := some (iteJumpSlice sl).startPC,
        values := v :: base, env := env, frames := frames } =
      some (⟨some sl.exitPC, v :: base, env, frames⟩ : State P) := by
    simp [step, hfetchJ, space_ite_jump_advance sl]
  have hlowerY := SourceEval.space_lower hy
  have hj : StepsWithin cap 1
      (⟨some (iteJumpSlice sl).startPC, v :: base, env, frames⟩ : State P)
      (⟨some sl.exitPC, v :: base, env, frames⟩ : State P) := by
    apply StepsWithin.succ
    · dsimp [cap, outSp]
      simp [contextSize]
      omega
    · exact hstepJ
    · apply StepsWithin.zero
      dsimp [cap, outSp]
      simp [contextSize]
      omega
  rw [← space_ite_yes_jump sl] at hj
  have hall := StepsWithin.trans (StepsWithin.trans (StepsWithin.trans hc'' hb) hy'') hj
  exact ⟨nc + 1 + ny + 1, by simpa [cap, outSp, Nat.add_assoc] using hall⟩

theorem evalSpace_iteFalse {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {c yes no : Expr F} {v : V}
    {tc sc tn sn : Nat}
    (hc : SourceEval P env c (.nat 0) tc sc)
    (_hn : SourceEval P env no v tn sn)
    (ihc : EvalSpaceSim P env c (.nat 0) sc)
    (ihn : EvalSpaceSim P env no v sn) :
    EvalSpaceSim P env (.ite c yes no) v
      (max sc (max sn (max (frameSize env) (V.size v)))) := by
  intro f base frames sl
  obtain ⟨nc, hc'⟩ := ihc f base frames (iteCondSlice sl)
  obtain ⟨nn, hn'⟩ := ihn f base frames (iteNoSlice sl)
  let outSp := max sc (max sn (max (frameSize env) (V.size v)))
  let cap := contextSize base frames + 4 * (outSp + 1)
  have hc'' : StepsWithin cap nc _ _ := StepsWithin.mono (by
    dsimp [cap, outSp]
    omega) hc'
  have hn'' : StepsWithin cap nn _ _ := StepsWithin.mono (by
    dsimp [cap, outSp]
    omega) hn'
  rw [space_ite_cond_start sl] at hc''
  have hfetch : fetch P (iteBranchSlice sl).startPC =
      .branch ((compileExpr yes).length + 2) := by
    simpa using (iteBranchSlice sl).fetch_start
  have hstep : step
      { pc := some (iteBranchSlice sl).startPC,
        values := V.nat 0 :: base, env := env, frames := frames } =
      some (⟨some (iteNoSlice sl).startPC, base, env, frames⟩ : State P) := by
    simp [step, hfetch, space_ite_false_advance sl]
  have hlowerC := SourceEval.space_lower hc
  have hb : StepsWithin cap 1
      (⟨some (iteBranchSlice sl).startPC, V.nat 0 :: base, env, frames⟩ : State P)
      (⟨some (iteNoSlice sl).startPC, base, env, frames⟩ : State P) := by
    apply StepsWithin.succ
    · dsimp [cap, outSp]
      simp [contextSize]
      omega
    · exact hstep
    · apply StepsWithin.zero
      dsimp [cap, outSp]
      simp [contextSize]
      omega
  rw [← space_ite_cond_branch sl] at hb
  rw [space_ite_no_exit sl] at hn''
  have hall := StepsWithin.trans (StepsWithin.trans hc'' hb) hn''
  exact ⟨nc + 1 + nn, by simpa [cap, outSp, Nat.add_assoc] using hall⟩

private theorem space_let_value_start {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {value body : Expr F}
    (sl : Slice P f (compileExpr (.letE value body))) :
    (letValueSlice sl).startPC = sl.startPC := by
  apply space_pc_eq
  simp [letValueSlice, Slice.sub]

private theorem space_let_value_enter {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {value body : Expr F}
    (sl : Slice P f (compileExpr (.letE value body))) :
    (letValueSlice sl).exitPC = (letEnterSlice sl).startPC := by
  apply space_pc_eq
  simp [letValueSlice, letEnterSlice, Slice.sub]

private theorem space_let_enter_body {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {value body : Expr F}
    (sl : Slice P f (compileExpr (.letE value body))) :
    (letEnterSlice sl).exitPC = (letBodySlice sl).startPC := by
  apply space_pc_eq
  simp [letEnterSlice, letBodySlice, Slice.sub]

private theorem space_let_body_exit {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {value body : Expr F}
    (sl : Slice P f (compileExpr (.letE value body))) :
    (letBodySlice sl).exitPC = (letExitSlice sl).startPC := by
  apply space_pc_eq
  simp [letBodySlice, letExitSlice, Slice.sub]

private theorem space_let_exit_outer {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {value body : Expr F}
    (sl : Slice P f (compileExpr (.letE value body))) :
    (letExitSlice sl).exitPC = sl.exitPC := by
  apply space_pc_eq
  simp [letExitSlice, Slice.sub, compileExpr]

theorem evalSpace_let {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {value body : Expr F} {a v : V}
    {ta sa tb sb : Nat}
    (ha : SourceEval P env value a ta sa)
    (hb : SourceEval P (a :: env) body v tb sb)
    (iha : EvalSpaceSim P env value a sa)
    (ihb : EvalSpaceSim P (a :: env) body v sb) :
    EvalSpaceSim P env (.letE value body) v
      (max sa (max (sb + savedFrameSize env)
        (max (frameSize (a :: env) + savedFrameSize env)
          (max (frameSize env) (V.size v))))) := by
  intro f base frames sl
  obtain ⟨na, ha'⟩ := iha f base frames (letValueSlice sl)
  obtain ⟨nb, hb'⟩ :=
    ihb f base (.letE env :: frames) (letBodySlice sl)
  let outSp := max sa (max (sb + savedFrameSize env)
    (max (frameSize (a :: env) + savedFrameSize env)
      (max (frameSize env) (V.size v))))
  let cap := contextSize base frames + 4 * (outSp + 1)
  have ha'' : StepsWithin cap na _ _ := StepsWithin.mono (by
    dsimp [cap, outSp]
    omega) ha'
  have hb'' : StepsWithin cap nb _ _ := StepsWithin.mono (by
    dsimp [cap, outSp]
    simp [contextSize]
    omega) hb'
  rw [space_let_value_start sl] at ha''
  have hfetchE : fetch P (letEnterSlice sl).startPC = .enterLet := by
    simpa using (letEnterSlice sl).fetch_start
  have hadvanceE : advance (letEnterSlice sl).startPC 1 =
      some (letEnterSlice sl).exitPC := by
    simpa using (letEnterSlice sl).advance_start_length
  have hstepE : step
      { pc := some (letEnterSlice sl).startPC,
        values := a :: base, env := env, frames := frames } =
      some (⟨some (letEnterSlice sl).exitPC, base, a :: env,
        .letE env :: frames⟩ : State P) := by
    simp [step, hfetchE, hadvanceE]
  have hlowerA := SourceEval.space_lower ha
  have he : StepsWithin cap 1
      (⟨some (letEnterSlice sl).startPC, a :: base, env, frames⟩ : State P)
      (⟨some (letEnterSlice sl).exitPC, base, a :: env,
        .letE env :: frames⟩ : State P) := by
    apply StepsWithin.succ
    · dsimp [cap, outSp]
      simp [contextSize]
      omega
    · exact hstepE
    · apply StepsWithin.zero
      dsimp [cap, outSp]
      simp [contextSize]
      omega
  rw [← space_let_value_enter sl] at he
  rw [← space_let_enter_body sl] at hb''
  have hfetchX : fetch P (letExitSlice sl).startPC = .exitLet := by
    simpa using (letExitSlice sl).fetch_start
  have hadvanceX : advance (letExitSlice sl).startPC 1 =
      some (letExitSlice sl).exitPC := by
    simpa using (letExitSlice sl).advance_start_length
  have hstepX : step
      { pc := some (letExitSlice sl).startPC,
        values := v :: base, env := a :: env, frames := .letE env :: frames } =
      some (⟨some (letExitSlice sl).exitPC, v :: base, env, frames⟩ : State P) := by
    simp [step, hfetchX, hadvanceX]
  have hlowerB := SourceEval.space_lower hb
  have hx : StepsWithin cap 1
      (⟨some (letExitSlice sl).startPC, v :: base, a :: env,
        .letE env :: frames⟩ : State P)
      (⟨some (letExitSlice sl).exitPC, v :: base, env, frames⟩ : State P) := by
    apply StepsWithin.succ
    · dsimp [cap, outSp]
      simp [contextSize]
      omega
    · exact hstepX
    · apply StepsWithin.zero
      dsimp [cap, outSp]
      simp [contextSize]
      omega
  rw [← space_let_body_exit sl] at hx
  rw [space_let_exit_outer sl] at hx
  have hall := StepsWithin.trans (StepsWithin.trans (StepsWithin.trans ha'' he) hb'') hx
  exact ⟨na + 1 + nb + 1, by simpa [cap, outSp, Nat.add_assoc] using hall⟩

private theorem space_call_args_start {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {caller fn : F} {args : List (Expr F)}
    (sl : Slice P caller (compileExpr (.call fn args))) :
    (callArgsSlice sl).startPC = sl.startPC := by
  apply space_pc_eq
  simp [callArgsSlice, Slice.sub]

private theorem space_call_args_instr {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {caller fn : F} {args : List (Expr F)}
    (sl : Slice P caller (compileExpr (.call fn args))) :
    (callArgsSlice sl).exitPC = (callInstrSlice sl).startPC := by
  apply space_pc_eq
  simp [callArgsSlice, callInstrSlice, Slice.sub]

private theorem space_call_instr_exit {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {caller fn : F} {args : List (Expr F)}
    (sl : Slice P caller (compileExpr (.call fn args))) :
    (callInstrSlice sl).exitPC = sl.exitPC := by
  apply space_pc_eq
  simp [callInstrSlice, Slice.sub, compileExpr]

theorem evalSpace_call {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {fn : F} {args : List (Expr F)}
    {values : List V} {v : V} {ta sa tb sb : Nat}
    (hargs : SourceEvalList P env args values ta sa)
    (harity : values.length = P.arity fn)
    (hbody : SourceEval P values (P.body fn) v tb sb)
    (ihargs : ListSpaceSim P env args values sa)
    (ihbody : EvalSpaceSim P values (P.body fn) v sb) :
    EvalSpaceSim P env (.call fn args) v
      (max sa (max (sb + savedFrameSize env)
        (max (frameSize values + savedFrameSize env)
          (max (frameSize env) (V.size v))))) := by
  intro caller base frames sl
  obtain ⟨na, ha⟩ := ihargs caller base frames (callArgsSlice sl)
  obtain ⟨nb, hb⟩ :=
    ihbody fn base (.call sl.exitPC env :: frames) (bodySlice P fn)
  let outSp := max sa (max (sb + savedFrameSize env)
    (max (frameSize values + savedFrameSize env)
      (max (frameSize env) (V.size v))))
  let cap := contextSize base frames + 4 * (outSp + 1)
  have ha' : StepsWithin cap na _ _ := StepsWithin.mono (by
    dsimp [cap, outSp]
    omega) ha
  have hb' : StepsWithin cap nb _ _ := StepsWithin.mono (by
    dsimp [cap, outSp]
    simp [contextSize]
    omega) hb
  rw [space_call_args_start sl] at ha'
  have hlen : args.length = values.length := SourceEvalList.length_eq hargs
  have hfetchC : fetch P (callInstrSlice sl).startPC = .call fn args.length := by
    simpa using (callInstrSlice sl).fetch_start
  have hadvanceC : advance (callInstrSlice sl).startPC 1 =
      some (callInstrSlice sl).exitPC := by
    simpa using (callInstrSlice sl).advance_start_length
  have htake : takeArgs args.length (values.reverse ++ base) =
      some (values, base) := by
    rw [hlen]
    exact takeArgs_reverse_append values base
  have hstepC : step
      { pc := some (callInstrSlice sl).startPC,
        values := values.reverse ++ base, env := env, frames := frames } =
      some (⟨some (bodySlice P fn).startPC, base, values,
        .call sl.exitPC env :: frames⟩ : State P) := by
    simp only [step, hfetchC]
    rw [htake]
    simp [harity, hadvanceC, space_call_instr_exit sl,
      bodySlice_start_eq_entryPC]
  have hlowerArgs := SourceEvalList.space_lower hargs
  have hc : StepsWithin cap 1
      (⟨some (callInstrSlice sl).startPC, values.reverse ++ base,
        env, frames⟩ : State P)
      (⟨some (bodySlice P fn).startPC, base, values,
        .call sl.exitPC env :: frames⟩ : State P) := by
    apply StepsWithin.succ
    · dsimp [cap, outSp]
      simp [contextSize, valuesSize_append, valuesSize_reverse]
      omega
    · exact hstepC
    · apply StepsWithin.zero
      dsimp [cap, outSp]
      simp [contextSize]
      omega
  rw [← space_call_args_instr sl] at hc
  have hstepR : step
      { pc := some (bodySlice P fn).exitPC,
        values := v :: base, env := values,
        frames := .call sl.exitPC env :: frames } =
      some (⟨some sl.exitPC, v :: base, env, frames⟩ : State P) := by
    simp [step, bodySlice_exit_fetch_ret]
  have hlowerBody := SourceEval.space_lower hbody
  have hr : StepsWithin cap 1
      (⟨some (bodySlice P fn).exitPC, v :: base, values,
        .call sl.exitPC env :: frames⟩ : State P)
      (⟨some sl.exitPC, v :: base, env, frames⟩ : State P) := by
    apply StepsWithin.succ
    · dsimp [cap, outSp]
      simp [contextSize]
      omega
    · exact hstepR
    · apply StepsWithin.zero
      dsimp [cap, outSp]
      simp [contextSize]
      omega
  have hall := StepsWithin.trans (StepsWithin.trans (StepsWithin.trans ha' hc) hb') hr
  exact ⟨na + 1 + nb + 1, by simpa [cap, outSp, Nat.add_assoc] using hall⟩

theorem foldSpace_zero {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {body : Expr F} {index : Nat} {acc : V} :
    FoldSpaceSim P env body index 0 acc acc
      (frameSize env + V.size acc + index.size) := by
  intro f count init ctx henv
  refine ⟨0, ?_⟩
  rw [FoldContext.state_zero]
  apply StepsWithin.zero
  simp [FoldContext.done, State.logicalSize, contextSize, henv]
  omega

theorem foldSpace_succ {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {body : Expr F} {index n : Nat}
    {acc next out : V} {tb sb tr sr : Nat}
    (hstep : SourceEval P ([.nat index, acc] ++ env) body next tb sb)
    (hrest : SourceFold P env body (index + 1) n next out tr sr)
    (ihstep : EvalSpaceSim P ([.nat index, acc] ++ env) body next sb)
    (ihrest : FoldSpaceSim P env body (index + 1) n next out sr) :
    FoldSpaceSim P env body index (n + 1) acc out
      (max (frameSize env + V.size out)
        (max (sb + foldFrameSize env index (n + 1))
          (max sr (frameSize env + V.size acc + V.size next +
            V.size (.nat index) + V.size (.nat (n + 1)))))) := by
  intro f count init ctx henv
  let outSp := max (frameSize env + V.size out)
    (max (sb + foldFrameSize env index (n + 1))
      (max sr (frameSize env + V.size acc + V.size next +
        V.size (.nat index) + V.size (.nat (n + 1)))))
  let cap := contextSize ctx.base ctx.frames + 4 * (outSp + 1)
  cases n with
  | zero =>
      obtain ⟨nb, hb⟩ :=
        ihstep f ctx.base (.fold index 1 ctx.env :: ctx.frames)
          (foldBodySlice ctx.sl)
      obtain ⟨nr, hr⟩ := ihrest f count init ctx henv
      have hb' : StepsWithin cap nb _ _ := StepsWithin.mono (by
        dsimp [cap, outSp]
        simp [contextSize, henv]
        omega) hb
      have hr' : StepsWithin cap nr _ _ := StepsWithin.mono (by
        dsimp [cap, outSp]
        omega) hr
      rw [← henv] at hb'
      rw [foldBody_next ctx.sl] at hb'
      have hs := step_of_steps_one
        (simulate_fold_next_final ctx index acc next)
      have hlower := SourceEval.space_lower hstep
      have hnext : StepsWithin cap (nr + 1)
          (⟨some (foldNextSlice ctx.sl).startPC, next :: ctx.base,
            [.nat index, acc] ++ ctx.env,
            .fold index 1 ctx.env :: ctx.frames⟩ : State P)
          (ctx.done out) := by
        apply StepsWithin.succ
        · dsimp [cap, outSp]
          simp [contextSize, frameSize, savedFrameSize,
            foldFrameSize, henv] at *
          omega
        · exact hs
        · have : ctx.state (index + 1) 0 next = ctx.done next := rfl
          simpa [this] using hr'
      have hall := StepsWithin.trans hb' hnext
      exact ⟨nb + (nr + 1), by
        simpa [cap, outSp, FoldContext.state] using hall⟩
  | succ n =>
      obtain ⟨nb, hb⟩ :=
        ihstep f ctx.base (.fold index (n + 2) ctx.env :: ctx.frames)
          (foldBodySlice ctx.sl)
      obtain ⟨nr, hr⟩ := ihrest f count init ctx henv
      have hrem : n + 2 = n + 1 + 1 := by omega
      have hb' : StepsWithin cap nb _ _ := StepsWithin.mono (by
        rw [hrem]
        dsimp [cap, outSp]
        simp [contextSize, henv]
        omega) hb
      have hr' : StepsWithin cap nr _ _ := StepsWithin.mono (by
        dsimp [cap, outSp]
        omega) hr
      rw [← henv] at hb'
      rw [foldBody_next ctx.sl] at hb'
      have hs := step_of_steps_one
        (simulate_fold_next_continue ctx index n acc next)
      have hlower := SourceEval.space_lower hstep
      have hnext : StepsWithin cap (nr + 1)
          (⟨some (foldNextSlice ctx.sl).startPC, next :: ctx.base,
            [.nat index, acc] ++ ctx.env,
            .fold index (n + 2) ctx.env :: ctx.frames⟩ : State P)
          (ctx.done out) := by
        apply StepsWithin.succ
        · dsimp [cap, outSp]
          rw [hrem]
          simp [contextSize, frameSize, savedFrameSize,
            foldFrameSize, henv] at *
          omega
        · exact hs
        · exact hr'
      have hall := StepsWithin.trans hb' hnext
      exact ⟨nb + (nr + 1), by
        simpa [cap, outSp, FoldContext.state] using hall⟩

theorem evalSpace_fold {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {count init body : Expr F}
    {n : Nat} {acc out : V} {tc sc ti si tf sf : Nat}
    (hcount : SourceEval P env count (.nat n) tc sc)
    (hinit : SourceEval P env init acc ti si)
    (_hfold : SourceFold P env body 0 n acc out tf sf)
    (ihcount : EvalSpaceSim P env count (.nat n) sc)
    (ihinit : EvalSpaceSim P env init acc si)
    (ihfold : FoldSpaceSim P env body 0 n acc out sf) :
    EvalSpaceSim P env (.fold count init body) out
      (max sc (max (si + V.size (.nat n))
        (max sf (max (frameSize env) (V.size out))))) := by
  intro f base frames sl
  let ctx : FoldContext P f count init body :=
    { sl := sl, env := env, base := base, frames := frames }
  obtain ⟨nc, hc⟩ := ihcount f base frames (foldCountSlice sl)
  obtain ⟨ni, hi⟩ := ihinit f (.nat n :: base) frames (foldInitialSlice sl)
  obtain ⟨nf, hf⟩ := ihfold f count init ctx rfl
  let outSp := max sc (max (si + V.size (.nat n))
    (max sf (max (frameSize env) (V.size out))))
  let cap := contextSize base frames + 4 * (outSp + 1)
  have hc' : StepsWithin cap nc _ _ := StepsWithin.mono (by
    dsimp [cap, outSp]
    omega) hc
  have hi' : StepsWithin cap ni _ _ := StepsWithin.mono (by
    dsimp [cap, outSp]
    simp [contextSize]
    omega) hi
  have hf' : StepsWithin cap nf _ _ := StepsWithin.mono (by
    dsimp [cap, outSp, ctx]
    omega) hf
  rw [foldCount_start sl] at hc'
  rw [← foldCount_initial sl] at hi'
  have hlowerC := SourceEval.space_lower hcount
  have hlowerI := SourceEval.space_lower hinit
  cases n with
  | zero =>
      have hs := step_of_steps_one (simulate_fold_init_zero ctx acc)
      have hstart : StepsWithin cap (nf + 1)
          (⟨some (foldInitInstrSlice sl).startPC,
            acc :: .nat 0 :: base, env, frames⟩ : State P)
          (ctx.done out) := by
        apply StepsWithin.succ
        · dsimp [cap, outSp]
          simp [contextSize]
          omega
        · exact hs
        · simpa [ctx] using hf'
      rw [← foldInitial_initInstr sl] at hstart
      have hall := StepsWithin.trans (StepsWithin.trans hc' hi') hstart
      exact ⟨nc + ni + (nf + 1), by
        simpa [cap, outSp, ctx, FoldContext.done, Nat.add_assoc] using hall⟩
  | succ n =>
      have hs := step_of_steps_one (simulate_fold_init_positive ctx n acc)
      have hstart : StepsWithin cap (nf + 1)
          (⟨some (foldInitInstrSlice sl).startPC,
            acc :: .nat (n + 1) :: base, env, frames⟩ : State P)
          (ctx.done out) := by
        apply StepsWithin.succ
        · dsimp [cap, outSp]
          simp [contextSize]
          omega
        · exact hs
        · exact hf'
      rw [← foldInitial_initInstr sl] at hstart
      have hall := StepsWithin.trans (StepsWithin.trans hc' hi') hstart
      exact ⟨nc + ni + (nf + 1), by
        simpa [cap, outSp, ctx, FoldContext.done, Nat.add_assoc] using hall⟩

end RegisterAutomata.PSpace.Lang.Runtime

namespace RegisterAutomata.PSpace.Lang.Runtime

private theorem sourceEval_space_sim {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {e : Expr F} {v : V} {t sp : Nat}
    (h : SourceEval P env e v t sp) : EvalSpaceSim P env e v sp := by
  exact SourceEval.rec
    (motive_1 := fun env e v _ sp _ => EvalSpaceSim P env e v sp)
    (motive_2 := fun env es vs _ sp _ => ListSpaceSim P env es vs sp)
    (motive_3 := fun env body i n acc out _ sp _ =>
      FoldSpaceSim P env body i n acc out sp)
    (fun hget => evalSpace_var hget)
    (evalSpace_lit)
    (fun hargs hop ihargs => evalSpace_op hargs hop ihargs)
    (fun hc hy ihc ihy => evalSpace_iteTrue hc hy ihc ihy)
    (fun hc hn ihc ihn => evalSpace_iteFalse hc hn ihc ihn)
    (fun ha hb iha ihb => evalSpace_let ha hb iha ihb)
    (fun hargs harity hbody ihargs ihbody =>
      evalSpace_call hargs harity hbody ihargs ihbody)
    (fun hcount hinit hfold ihcount ihinit ihfold =>
      evalSpace_fold hcount hinit hfold ihcount ihinit ihfold)
    (listSpace_nil)
    (fun _ _ ihhead ihtail => listSpace_cons ihhead ihtail)
    (foldSpace_zero)
    (fun hstep hrest ihstep ihrest =>
      foldSpace_succ hstep hrest ihstep ihrest)
    h

private theorem sourceEvalList_space_sim {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {es : List (Expr F)} {vs : List V}
    {t sp : Nat} (h : SourceEvalList P env es vs t sp) :
    ListSpaceSim P env es vs sp := by
  exact SourceEvalList.rec
    (motive_1 := fun env e v _ sp _ => EvalSpaceSim P env e v sp)
    (motive_2 := fun env es vs _ sp _ => ListSpaceSim P env es vs sp)
    (motive_3 := fun env body i n acc out _ sp _ =>
      FoldSpaceSim P env body i n acc out sp)
    (fun hget => evalSpace_var hget)
    (evalSpace_lit)
    (fun hargs hop ihargs => evalSpace_op hargs hop ihargs)
    (fun hc hy ihc ihy => evalSpace_iteTrue hc hy ihc ihy)
    (fun hc hn ihc ihn => evalSpace_iteFalse hc hn ihc ihn)
    (fun ha hb iha ihb => evalSpace_let ha hb iha ihb)
    (fun hargs harity hbody ihargs ihbody =>
      evalSpace_call hargs harity hbody ihargs ihbody)
    (fun hcount hinit hfold ihcount ihinit ihfold =>
      evalSpace_fold hcount hinit hfold ihcount ihinit ihfold)
    (listSpace_nil)
    (fun _ _ ihhead ihtail => listSpace_cons ihhead ihtail)
    (foldSpace_zero)
    (fun hstep hrest ihstep ihrest =>
      foldSpace_succ hstep hrest ihstep ihrest)
    h

private theorem sourceFold_space_sim {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {body : Expr F} {index remaining : Nat}
    {acc out : V} {t sp : Nat}
    (h : SourceFold P env body index remaining acc out t sp) :
    FoldSpaceSim P env body index remaining acc out sp := by
  exact SourceFold.rec
    (motive_1 := fun env e v _ sp _ => EvalSpaceSim P env e v sp)
    (motive_2 := fun env es vs _ sp _ => ListSpaceSim P env es vs sp)
    (motive_3 := fun env body i n acc out _ sp _ =>
      FoldSpaceSim P env body i n acc out sp)
    (fun hget => evalSpace_var hget)
    (evalSpace_lit)
    (fun hargs hop ihargs => evalSpace_op hargs hop ihargs)
    (fun hc hy ihc ihy => evalSpace_iteTrue hc hy ihc ihy)
    (fun hc hn ihc ihn => evalSpace_iteFalse hc hn ihc ihn)
    (fun ha hb iha ihb => evalSpace_let ha hb iha ihb)
    (fun hargs harity hbody ihargs ihbody =>
      evalSpace_call hargs harity hbody ihargs ihbody)
    (fun hcount hinit hfold ihcount ihinit ihfold =>
      evalSpace_fold hcount hinit hfold ihcount ihinit ihfold)
    (listSpace_nil)
    (fun _ _ ihhead ihtail => listSpace_cons ihhead ihtail)
    (foldSpace_zero)
    (fun hstep hrest ihstep ihrest =>
      foldSpace_succ hstep hrest ihstep ihrest)
    h

end RegisterAutomata.PSpace.Lang.Runtime

namespace RegisterAutomata.PSpace.Lang

open Runtime

theorem SourceEval.toStepsWithin {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {e : Expr F} {v : V} {t sp : Nat}
    (h : SourceEval P env e v t sp) {f : F} {base : List V}
    {frames : List (Frame P)} (sl : Slice P f (compileExpr e)) :
    ∃ n, StepsWithin (contextSize base frames + 4 * (sp + 1)) n
      { pc := some sl.startPC, values := base, env := env, frames := frames }
      { pc := some sl.exitPC, values := v :: base, env := env, frames := frames } :=
  sourceEval_space_sim h f base frames sl

theorem SourceEvalList.toStepsWithin {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {es : List (Expr F)} {vs : List V}
    {t sp : Nat} (h : SourceEvalList P env es vs t sp) {f : F}
    {base : List V} {frames : List (Frame P)}
    (sl : Slice P f (compileExprs es)) :
    ∃ n, StepsWithin (contextSize base frames + 4 * (sp + 1)) n
      { pc := some sl.startPC, values := base, env := env, frames := frames }
      { pc := some sl.exitPC, values := vs.reverse ++ base,
        env := env, frames := frames } :=
  sourceEvalList_space_sim h f base frames sl

theorem SourceFold.toStepsWithin {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {body : Expr F} {index remaining : Nat}
    {acc out : V} {t sp : Nat}
    (h : SourceFold P env body index remaining acc out t sp)
    {f : F} {count init : Expr F} (ctx : FoldContext P f count init body)
    (henv : ctx.env = env) :
    ∃ n, StepsWithin (contextSize ctx.base ctx.frames + 4 * (sp + 1)) n
      (ctx.state index remaining acc) (ctx.done out) :=
  sourceFold_space_sim h f count init ctx henv

theorem SourceEval.mainBody_to_haltStepsWithin {F : Type}
    [Fintype F] [DecidableEq F]
    {P : Program F} {x : List Bool} {v : V} {t sp : Nat}
    (h : SourceEval P [bitsV x] (P.body P.main) v t sp) :
    ∃ n, StepsWithin (4 * (sp + 1)) n (initialState P x)
      { pc := none, values := [v], env := [bitsV x], frames := [] } := by
  obtain ⟨n, hbody⟩ :=
    h.toStepsWithin (base := []) (frames := []) (bodySlice P P.main)
  have hbody' : StepsWithin (4 * (sp + 1)) n (initialState P x)
      { pc := some (bodySlice P P.main).exitPC,
        values := [v], env := [bitsV x], frames := [] } := by
    simpa [initialState, bodySlice_start_eq_entryPC, contextSize] using hbody
  have hlower := SourceEval.space_lower h
  have henvSize : 1 + V.size (bitsV x) ≤ sp := by
    simpa [frameSize] using hlower.1
  have hstep : step
      { pc := some (bodySlice P P.main).exitPC,
        values := [v], env := [bitsV x], frames := [] } =
      some (⟨none, [v], [bitsV x], []⟩ : State P) := by
    simp [step, bodySlice_exit_fetch_ret]
  have hret : StepsWithin (4 * (sp + 1)) 1
      (⟨some (bodySlice P P.main).exitPC, [v], [bitsV x], []⟩ : State P)
      (⟨none, [v], [bitsV x], []⟩ : State P) := by
    apply StepsWithin.succ
    · simp [State.logicalSize, frameSize]
      omega
    · exact hstep
    · apply StepsWithin.zero
      simp [State.logicalSize, frameSize]
      omega
  exact ⟨n + 1, StepsWithin.trans hbody' hret⟩

theorem SourceEval.mainCall_to_haltStepsWithin {F : Type}
    [Fintype F] [DecidableEq F]
    {P : Program F} {x : List Bool} {v : V} {t sp : Nat}
    (h : SourceEval P [] (mainCall P x) v t sp) :
    ∃ n, StepsWithin (4 * (sp + 1)) n (initialState P x)
      { pc := none, values := [v], env := [bitsV x], frames := [] } := by
  have hcall : SourceEval P [] (.call P.main [.lit (bitsV x)]) v t sp := by
    simpa [mainCall] using h
  cases hcall with
  | call hargs harity hbody =>
      cases hargs with
      | cons head tail =>
          cases head
          cases tail
          obtain ⟨n, hs⟩ := hbody.mainBody_to_haltStepsWithin
          exact ⟨n, StepsWithin.mono (by omega) hs⟩

end RegisterAutomata.PSpace.Lang
