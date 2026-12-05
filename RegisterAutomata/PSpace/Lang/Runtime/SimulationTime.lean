import RegisterAutomata.PSpace.Lang.Runtime.SimulationCorrect
import RegisterAutomata.PSpace.Lang.Runtime.SimulationEntry

namespace RegisterAutomata.PSpace.Lang.Runtime

/-! Time-preserving source-to-VM simulation.  Unlike `EvalSim`, these
predicates retain the source time index and certify a concrete linear bound. -/

def EvalTimeSim {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (env : List V) (e : Expr F) (v : V) (t : Nat) : Prop :=
  ∀ (f : F) (base : List V) (frames : List (Frame P))
    (sl : Slice P f (compileExpr e)),
    ∃ n, n ≤ 2 * t ∧ Steps n
      { pc := some sl.startPC, values := base, env := env, frames := frames }
      { pc := some sl.exitPC, values := v :: base, env := env, frames := frames }

def ListTimeSim {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (env : List V) (es : List (Expr F))
    (vs : List V) (t : Nat) : Prop :=
  ∀ (f : F) (base : List V) (frames : List (Frame P))
    (sl : Slice P f (compileExprs es)),
    ∃ n, n ≤ 2 * t ∧ Steps n
      { pc := some sl.startPC, values := base, env := env, frames := frames }
      { pc := some sl.exitPC, values := vs.reverse ++ base,
        env := env, frames := frames }

def FoldTimeSim {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (env : List V) (body : Expr F)
    (index remaining : Nat) (acc out : V) (t : Nat) : Prop :=
  ∀ (f : F) (count init : Expr F) (ctx : FoldContext P f count init body),
    ctx.env = env →
    ∃ n, n ≤ 2 * t ∧ Steps n (ctx.state index remaining acc) (ctx.done out)

private theorem pc_eq {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {a b : Fin (functionCode P f).length}
    (h : a.val = b.val) : (⟨f, a⟩ : PC P) = ⟨f, b⟩ := by
  apply Sigma.ext
  · rfl
  · exact heq_of_eq (Fin.ext h)

private theorem time_exprs_head_start {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {e : Expr F} {es : List (Expr F)}
    (sl : Slice P f (compileExprs (e :: es))) :
    (exprsHeadSlice sl).startPC = sl.startPC := by
  apply pc_eq
  simp [exprsHeadSlice, Slice.sub]

private theorem time_exprs_adjacent {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {e : Expr F} {es : List (Expr F)}
    (sl : Slice P f (compileExprs (e :: es))) :
    (exprsHeadSlice sl).exitPC = (exprsTailSlice sl).startPC := by
  apply pc_eq
  simp [exprsHeadSlice, exprsTailSlice, Slice.sub]

private theorem time_exprs_tail_exit {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {e : Expr F} {es : List (Expr F)}
    (sl : Slice P f (compileExprs (e :: es))) :
    (exprsTailSlice sl).exitPC = sl.exitPC := by
  apply pc_eq
  simp [exprsTailSlice, Slice.sub]

private theorem time_op_args_start {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {o : Op} {args : List (Expr F)}
    (sl : Slice P f (compileExpr (.op o args))) :
    (opArgsSlice sl).startPC = sl.startPC := by
  apply pc_eq
  simp [opArgsSlice, Slice.sub]

private theorem time_op_adjacent {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {o : Op} {args : List (Expr F)}
    (sl : Slice P f (compileExpr (.op o args))) :
    (opArgsSlice sl).exitPC = (opApplySlice sl).startPC := by
  apply pc_eq
  simp [opArgsSlice, opApplySlice, Slice.sub]

private theorem time_op_exit {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {o : Op} {args : List (Expr F)}
    (sl : Slice P f (compileExpr (.op o args))) :
    (opApplySlice sl).exitPC = sl.exitPC := by
  apply pc_eq
  simp [opApplySlice, Slice.sub, compileExpr]

private theorem time_ite_cond_start {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {c yes no : Expr F}
    (sl : Slice P f (compileExpr (.ite c yes no))) :
    (iteCondSlice sl).startPC = sl.startPC := by
  apply pc_eq
  simp [iteCondSlice, Slice.sub]

private theorem time_ite_cond_branch {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {c yes no : Expr F}
    (sl : Slice P f (compileExpr (.ite c yes no))) :
    (iteCondSlice sl).exitPC = (iteBranchSlice sl).startPC := by
  apply pc_eq
  simp [iteCondSlice, iteBranchSlice, Slice.sub]

private theorem time_ite_branch_yes {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {c yes no : Expr F}
    (sl : Slice P f (compileExpr (.ite c yes no))) :
    (iteBranchSlice sl).exitPC = (iteYesSlice sl).startPC := by
  apply pc_eq
  simp [iteBranchSlice, iteYesSlice, Slice.sub]

private theorem time_ite_yes_jump {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {c yes no : Expr F}
    (sl : Slice P f (compileExpr (.ite c yes no))) :
    (iteYesSlice sl).exitPC = (iteJumpSlice sl).startPC := by
  apply pc_eq
  simp [iteYesSlice, iteJumpSlice, Slice.sub]

private theorem time_ite_no_exit {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {c yes no : Expr F}
    (sl : Slice P f (compileExpr (.ite c yes no))) :
    (iteNoSlice sl).exitPC = sl.exitPC := by
  apply pc_eq
  simp [iteNoSlice, Slice.sub, compileExpr]

private theorem time_ite_false_advance {F : Type} [Fintype F] [DecidableEq F]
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

private theorem time_ite_jump_advance {F : Type} [Fintype F] [DecidableEq F]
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

private theorem time_let_value_start {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {value body : Expr F}
    (sl : Slice P f (compileExpr (.letE value body))) :
    (letValueSlice sl).startPC = sl.startPC := by
  apply pc_eq
  simp [letValueSlice, Slice.sub]

private theorem time_let_value_enter {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {value body : Expr F}
    (sl : Slice P f (compileExpr (.letE value body))) :
    (letValueSlice sl).exitPC = (letEnterSlice sl).startPC := by
  apply pc_eq
  simp [letValueSlice, letEnterSlice, Slice.sub]

private theorem time_let_enter_body {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {value body : Expr F}
    (sl : Slice P f (compileExpr (.letE value body))) :
    (letEnterSlice sl).exitPC = (letBodySlice sl).startPC := by
  apply pc_eq
  simp [letEnterSlice, letBodySlice, Slice.sub]

private theorem time_let_body_exit {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {value body : Expr F}
    (sl : Slice P f (compileExpr (.letE value body))) :
    (letBodySlice sl).exitPC = (letExitSlice sl).startPC := by
  apply pc_eq
  simp [letBodySlice, letExitSlice, Slice.sub]

private theorem time_let_exit_outer {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {value body : Expr F}
    (sl : Slice P f (compileExpr (.letE value body))) :
    (letExitSlice sl).exitPC = sl.exitPC := by
  apply pc_eq
  simp [letExitSlice, Slice.sub, compileExpr]

private theorem time_call_args_start {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {caller fn : F} {args : List (Expr F)}
    (sl : Slice P caller (compileExpr (.call fn args))) :
    (callArgsSlice sl).startPC = sl.startPC := by
  apply pc_eq
  simp [callArgsSlice, Slice.sub]

private theorem time_call_args_instr {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {caller fn : F} {args : List (Expr F)}
    (sl : Slice P caller (compileExpr (.call fn args))) :
    (callArgsSlice sl).exitPC = (callInstrSlice sl).startPC := by
  apply pc_eq
  simp [callArgsSlice, callInstrSlice, Slice.sub]

private theorem time_call_instr_exit {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {caller fn : F} {args : List (Expr F)}
    (sl : Slice P caller (compileExpr (.call fn args))) :
    (callInstrSlice sl).exitPC = sl.exitPC := by
  apply pc_eq
  simp [callInstrSlice, Slice.sub, compileExpr]

private theorem evalTime_var {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {i : Nat} {v : V}
    (hget : env[i]? = some v) : EvalTimeSim P env (.var i) v 1 := by
  intro f base frames sl
  exact ⟨1, by omega, simulate_var (SourceEval.var hget) sl⟩

private theorem evalTime_lit {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {v : V} : EvalTimeSim P env (.lit v) v 1 := by
  intro f base frames sl
  exact ⟨1, by omega, simulate_lit SourceEval.lit sl⟩

private theorem listTime_nil {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} : ListTimeSim P env [] [] 0 := by
  intro f base frames sl
  exact ⟨0, by omega, simulate_exprs_nil sl⟩

private theorem listTime_cons {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {e : Expr F} {es : List (Expr F)}
    {v : V} {vs : List V} {te ts : Nat}
    (ihhead : EvalTimeSim P env e v te)
    (ihtail : ListTimeSim P env es vs ts) :
    ListTimeSim P env (e :: es) (v :: vs) (te + ts) := by
  intro f base frames sl
  obtain ⟨nh, hnh, hh⟩ := ihhead f base frames (exprsHeadSlice sl)
  obtain ⟨nt, hnt, ht⟩ := ihtail f (v :: base) frames (exprsTailSlice sl)
  rw [time_exprs_head_start sl] at hh
  rw [← time_exprs_adjacent sl] at ht
  have hall := Steps.trans hh ht
  rw [time_exprs_tail_exit sl] at hall
  refine ⟨nh + nt, by omega, ?_⟩
  simpa using hall

private theorem evalTime_op {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {o : Op} {args : List (Expr F)}
    {values : List V} {v : V} {t sp : Nat}
    (hargs : SourceEvalList P env args values t sp)
    (hop : evalOp o values = some v)
    (ihargs : ListTimeSim P env args values t) :
    EvalTimeSim P env (.op o args) v (t + 1) := by
  intro f base frames sl
  obtain ⟨n, hn, hs⟩ := ihargs f base frames (opArgsSlice sl)
  rw [time_op_args_start sl] at hs
  have hlen : args.length = values.length := SourceEvalList.length_eq hargs
  have hfetch : fetch P (opApplySlice sl).startPC = .apply o args.length := by
    simpa using (opApplySlice sl).fetch_start
  have hadvance : advance (opApplySlice sl).startPC 1 =
      some (opApplySlice sl).exitPC := by
    simpa using (opApplySlice sl).advance_start_length
  have happly : Steps 1
      { pc := some (opApplySlice sl).startPC,
        values := values.reverse ++ base, env := env, frames := frames }
      { pc := some (opApplySlice sl).exitPC,
        values := v :: base, env := env, frames := frames } := by
    apply Steps.one
    simp [step, hfetch, hlen, takeArgs_reverse_append, hop, hadvance]
  rw [← time_op_adjacent sl] at happly
  have hall := Steps.trans hs happly
  rw [time_op_exit sl] at hall
  exact ⟨n + 1, by omega, hall⟩

private theorem evalTime_iteTrue {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {c yes no : Expr F} {v : V}
    {tc ty : Nat}
    (ihc : EvalTimeSim P env c (.nat 1) tc)
    (ihy : EvalTimeSim P env yes v ty) :
    EvalTimeSim P env (.ite c yes no) v (tc + ty + 1) := by
  intro f base frames sl
  obtain ⟨nc, hnc, hc⟩ := ihc f base frames (iteCondSlice sl)
  obtain ⟨ny, hny, hy⟩ := ihy f base frames (iteYesSlice sl)
  rw [time_ite_cond_start sl] at hc
  have hfetchB : fetch P (iteBranchSlice sl).startPC =
      .branch ((compileExpr yes).length + 2) := by
    simpa using (iteBranchSlice sl).fetch_start
  have hadvanceB : advance (iteBranchSlice sl).startPC 1 =
      some (iteBranchSlice sl).exitPC := by
    simpa using (iteBranchSlice sl).advance_start_length
  have hb : Steps 1
      { pc := some (iteBranchSlice sl).startPC,
        values := .nat 1 :: base, env := env, frames := frames }
      { pc := some (iteBranchSlice sl).exitPC,
        values := base, env := env, frames := frames } := by
    apply Steps.one
    simp [step, hfetchB, hadvanceB]
  rw [← time_ite_cond_branch sl] at hb
  rw [← time_ite_branch_yes sl] at hy
  have hfetchJ : fetch P (iteJumpSlice sl).startPC =
      .jump ((compileExpr no).length + 1) := by
    simpa using (iteJumpSlice sl).fetch_start
  have hj : Steps 1
      { pc := some (iteJumpSlice sl).startPC,
        values := v :: base, env := env, frames := frames }
      { pc := some sl.exitPC, values := v :: base, env := env, frames := frames } := by
    apply Steps.one
    simp [step, hfetchJ, time_ite_jump_advance sl]
  rw [← time_ite_yes_jump sl] at hj
  exact ⟨nc + 1 + ny + 1, by omega,
    Steps.trans (Steps.trans (Steps.trans hc hb) hy) hj⟩

private theorem evalTime_iteFalse {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {c yes no : Expr F} {v : V}
    {tc tn : Nat}
    (ihc : EvalTimeSim P env c (.nat 0) tc)
    (ihn : EvalTimeSim P env no v tn) :
    EvalTimeSim P env (.ite c yes no) v (tc + tn + 1) := by
  intro f base frames sl
  obtain ⟨nc, hnc, hc⟩ := ihc f base frames (iteCondSlice sl)
  obtain ⟨nn, hnn, hn⟩ := ihn f base frames (iteNoSlice sl)
  rw [time_ite_cond_start sl] at hc
  have hfetch : fetch P (iteBranchSlice sl).startPC =
      .branch ((compileExpr yes).length + 2) := by
    simpa using (iteBranchSlice sl).fetch_start
  have hb : Steps 1
      { pc := some (iteBranchSlice sl).startPC,
        values := .nat 0 :: base, env := env, frames := frames }
      { pc := some (iteNoSlice sl).startPC,
        values := base, env := env, frames := frames } := by
    apply Steps.one
    simp [step, hfetch, time_ite_false_advance sl]
  rw [← time_ite_cond_branch sl] at hb
  rw [time_ite_no_exit sl] at hn
  exact ⟨nc + 1 + nn, by omega, Steps.trans (Steps.trans hc hb) hn⟩

private theorem evalTime_let {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {value body : Expr F} {a v : V}
    {ta tb : Nat}
    (iha : EvalTimeSim P env value a ta)
    (ihb : EvalTimeSim P (a :: env) body v tb) :
    EvalTimeSim P env (.letE value body) v (ta + tb + 1) := by
  intro f base frames sl
  obtain ⟨na, hna, ha⟩ := iha f base frames (letValueSlice sl)
  obtain ⟨nb, hnb, hb⟩ := ihb f base (.letE env :: frames) (letBodySlice sl)
  rw [time_let_value_start sl] at ha
  have hfetchE : fetch P (letEnterSlice sl).startPC = .enterLet := by
    simpa using (letEnterSlice sl).fetch_start
  have hadvanceE : advance (letEnterSlice sl).startPC 1 =
      some (letEnterSlice sl).exitPC := by
    simpa using (letEnterSlice sl).advance_start_length
  have he : Steps 1
      { pc := some (letEnterSlice sl).startPC,
        values := a :: base, env := env, frames := frames }
      { pc := some (letEnterSlice sl).exitPC,
        values := base, env := a :: env, frames := .letE env :: frames } := by
    apply Steps.one
    simp [step, hfetchE, hadvanceE]
  rw [← time_let_value_enter sl] at he
  rw [← time_let_enter_body sl] at hb
  have hfetchX : fetch P (letExitSlice sl).startPC = .exitLet := by
    simpa using (letExitSlice sl).fetch_start
  have hadvanceX : advance (letExitSlice sl).startPC 1 =
      some (letExitSlice sl).exitPC := by
    simpa using (letExitSlice sl).advance_start_length
  have hx : Steps 1
      { pc := some (letExitSlice sl).startPC,
        values := v :: base, env := a :: env, frames := .letE env :: frames }
      { pc := some (letExitSlice sl).exitPC,
        values := v :: base, env := env, frames := frames } := by
    apply Steps.one
    simp [step, hfetchX, hadvanceX]
  rw [← time_let_body_exit sl] at hx
  rw [time_let_exit_outer sl] at hx
  exact ⟨na + 1 + nb + 1, by omega,
    Steps.trans (Steps.trans (Steps.trans ha he) hb) hx⟩

private theorem evalTime_call {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {fn : F} {args : List (Expr F)}
    {values : List V} {v : V} {ta tb sa : Nat}
    (hargs : SourceEvalList P env args values ta sa)
    (harity : values.length = P.arity fn)
    (ihargs : ListTimeSim P env args values ta)
    (ihbody : EvalTimeSim P values (P.body fn) v tb) :
    EvalTimeSim P env (.call fn args) v (ta + tb + 1) := by
  intro caller base frames sl
  obtain ⟨na, hna, ha⟩ := ihargs caller base frames (callArgsSlice sl)
  obtain ⟨nb, hnb, hb⟩ :=
    ihbody fn base (.call sl.exitPC env :: frames) (bodySlice P fn)
  rw [time_call_args_start sl] at ha
  have hlen : args.length = values.length := SourceEvalList.length_eq hargs
  have hfetch : fetch P (callInstrSlice sl).startPC = .call fn args.length := by
    simpa using (callInstrSlice sl).fetch_start
  have hadvance : advance (callInstrSlice sl).startPC 1 =
      some (callInstrSlice sl).exitPC := by
    simpa using (callInstrSlice sl).advance_start_length
  have htake : takeArgs args.length (values.reverse ++ base) = some (values, base) := by
    rw [hlen]
    exact takeArgs_reverse_append values base
  have hc : Steps 1
      { pc := some (callInstrSlice sl).startPC,
        values := values.reverse ++ base, env := env, frames := frames }
      { pc := some (bodySlice P fn).startPC,
        values := base, env := values, frames := .call sl.exitPC env :: frames } := by
    apply Steps.one
    simp only [step, hfetch]
    rw [htake]
    simp [harity, hadvance, time_call_instr_exit sl, bodySlice_start_eq_entryPC]
  rw [← time_call_args_instr sl] at hc
  have hr : Steps 1
      { pc := some (bodySlice P fn).exitPC,
        values := v :: base, env := values, frames := .call sl.exitPC env :: frames }
      { pc := some sl.exitPC, values := v :: base, env := env, frames := frames } := by
    apply Steps.one
    simp [step, bodySlice_exit_fetch_ret]
  exact ⟨na + 1 + nb + 1, by omega,
    Steps.trans (Steps.trans (Steps.trans ha hc) hb) hr⟩

private theorem foldTime_zero {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {body : Expr F} {index : Nat} {acc : V} :
    FoldTimeSim P env body index 0 acc acc 0 := by
  intro f count init ctx henv
  exact ⟨0, by omega, simulate_fold_zero ctx index acc⟩

private theorem foldTime_succ {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {body : Expr F} {index n : Nat}
    {acc next out : V} {t₁ t₂ : Nat}
    (ihstep : EvalTimeSim P ([.nat index, acc] ++ env) body next t₁)
    (ihrest : FoldTimeSim P env body (index + 1) n next out t₂) :
    FoldTimeSim P env body index (n + 1) acc out (t₁ + t₂ + 1) := by
  intro f count init ctx henv
  cases n with
  | zero =>
      obtain ⟨nb, hnb, hb⟩ :=
        ihstep f ctx.base (.fold index 1 ctx.env :: ctx.frames) (foldBodySlice ctx.sl)
      rw [← henv] at hb
      obtain ⟨nr, hnr, hr⟩ := ihrest f count init ctx henv
      have hn := simulate_fold_next_final ctx index acc next
      rw [foldBody_next ctx.sl] at hb
      have hr' : Steps nr (ctx.done next) (ctx.done out) := by simpa using hr
      exact ⟨nb + 1 + nr, by omega, Steps.trans (Steps.trans hb hn) hr'⟩
  | succ n =>
      obtain ⟨nb, hnb, hb⟩ :=
        ihstep f ctx.base (.fold index (n + 2) ctx.env :: ctx.frames)
          (foldBodySlice ctx.sl)
      rw [← henv] at hb
      obtain ⟨nr, hnr, hr⟩ := ihrest f count init ctx henv
      have hn := simulate_fold_next_continue ctx index n acc next
      rw [foldBody_next ctx.sl] at hb
      exact ⟨nb + 1 + nr, by omega, Steps.trans (Steps.trans hb hn) hr⟩

private theorem evalTime_fold {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {count init body : Expr F}
    {n : Nat} {acc out : V} {tc ti tf : Nat}
    (ihcount : EvalTimeSim P env count (.nat n) tc)
    (ihinit : EvalTimeSim P env init acc ti)
    (ihfold : FoldTimeSim P env body 0 n acc out tf) :
    EvalTimeSim P env (.fold count init body) out (tc + ti + tf + 1) := by
  intro f base frames sl
  let ctx : FoldContext P f count init body :=
    { sl := sl, env := env, base := base, frames := frames }
  obtain ⟨nc, hnc, hc⟩ := ihcount f base frames (foldCountSlice sl)
  obtain ⟨ni, hni, hi⟩ := ihinit f (.nat n :: base) frames (foldInitialSlice sl)
  obtain ⟨nf, hnf, hf⟩ := ihfold f count init ctx rfl
  rw [foldCount_start sl] at hc
  rw [← foldCount_initial sl] at hi
  cases n with
  | zero =>
      have hs := simulate_fold_init_zero ctx acc
      rw [← foldInitial_initInstr sl] at hs
      exact ⟨nc + ni + 1 + nf, by omega,
        Steps.trans (Steps.trans (Steps.trans hc hi) hs) hf⟩
  | succ n =>
      have hs := simulate_fold_init_positive ctx n acc
      rw [← foldInitial_initInstr sl] at hs
      exact ⟨nc + ni + 1 + nf, by omega,
        Steps.trans (Steps.trans (Steps.trans hc hi) hs) hf⟩

private theorem sourceEval_time_sim {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {e : Expr F} {v : V} {t sp : Nat}
    (h : SourceEval P env e v t sp) : EvalTimeSim P env e v t := by
  exact SourceEval.rec
    (motive_1 := fun env e v t _ _ => EvalTimeSim P env e v t)
    (motive_2 := fun env es vs t _ _ => ListTimeSim P env es vs t)
    (motive_3 := fun env body i n acc out t _ _ => FoldTimeSim P env body i n acc out t)
    (fun hget => evalTime_var hget)
    (evalTime_lit)
    (fun hargs hop ihargs => evalTime_op hargs hop ihargs)
    (fun _ _ ihc ihy => evalTime_iteTrue ihc ihy)
    (fun _ _ ihc ihn => evalTime_iteFalse ihc ihn)
    (fun _ _ iha ihb => evalTime_let iha ihb)
    (fun hargs harity _ ihargs ihbody => evalTime_call hargs harity ihargs ihbody)
    (fun _ _ _ ihcount ihinit ihfold => evalTime_fold ihcount ihinit ihfold)
    (listTime_nil)
    (fun _ _ ihhead ihtail => listTime_cons ihhead ihtail)
    (foldTime_zero)
    (fun _ _ ihstep ihrest => foldTime_succ ihstep ihrest)
    h

private theorem sourceEvalList_time_sim {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {es : List (Expr F)} {vs : List V}
    {t sp : Nat} (h : SourceEvalList P env es vs t sp) :
    ListTimeSim P env es vs t := by
  exact SourceEvalList.rec
    (motive_1 := fun env e v t _ _ => EvalTimeSim P env e v t)
    (motive_2 := fun env es vs t _ _ => ListTimeSim P env es vs t)
    (motive_3 := fun env body i n acc out t _ _ => FoldTimeSim P env body i n acc out t)
    (fun hget => evalTime_var hget)
    (evalTime_lit)
    (fun hargs hop ihargs => evalTime_op hargs hop ihargs)
    (fun _ _ ihc ihy => evalTime_iteTrue ihc ihy)
    (fun _ _ ihc ihn => evalTime_iteFalse ihc ihn)
    (fun _ _ iha ihb => evalTime_let iha ihb)
    (fun hargs harity _ ihargs ihbody => evalTime_call hargs harity ihargs ihbody)
    (fun _ _ _ ihcount ihinit ihfold => evalTime_fold ihcount ihinit ihfold)
    (listTime_nil)
    (fun _ _ ihhead ihtail => listTime_cons ihhead ihtail)
    (foldTime_zero)
    (fun _ _ ihstep ihrest => foldTime_succ ihstep ihrest)
    h

private theorem sourceFold_time_sim {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {body : Expr F} {index remaining : Nat}
    {acc out : V} {t sp : Nat}
    (h : SourceFold P env body index remaining acc out t sp) :
    FoldTimeSim P env body index remaining acc out t := by
  exact SourceFold.rec
    (motive_1 := fun env e v t _ _ => EvalTimeSim P env e v t)
    (motive_2 := fun env es vs t _ _ => ListTimeSim P env es vs t)
    (motive_3 := fun env body i n acc out t _ _ => FoldTimeSim P env body i n acc out t)
    (fun hget => evalTime_var hget)
    (evalTime_lit)
    (fun hargs hop ihargs => evalTime_op hargs hop ihargs)
    (fun _ _ ihc ihy => evalTime_iteTrue ihc ihy)
    (fun _ _ ihc ihn => evalTime_iteFalse ihc ihn)
    (fun _ _ iha ihb => evalTime_let iha ihb)
    (fun hargs harity _ ihargs ihbody => evalTime_call hargs harity ihargs ihbody)
    (fun _ _ _ ihcount ihinit ihfold => evalTime_fold ihcount ihinit ihfold)
    (listTime_nil)
    (fun _ _ ihhead ihtail => listTime_cons ihhead ihtail)
    (foldTime_zero)
    (fun _ _ ihstep ihrest => foldTime_succ ihstep ihrest)
    h

end RegisterAutomata.PSpace.Lang.Runtime

namespace RegisterAutomata.PSpace.Lang

open Runtime

theorem SourceEval.toSteps_time {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {e : Expr F} {v : V} {t sp : Nat}
    (h : SourceEval P env e v t sp) {f : F} {base : List V}
    {frames : List (Frame P)} (sl : Slice P f (compileExpr e)) :
    ∃ n, n ≤ 2 * t ∧ Steps n
      { pc := some sl.startPC, values := base, env := env, frames := frames }
      { pc := some sl.exitPC, values := v :: base, env := env, frames := frames } :=
  sourceEval_time_sim h f base frames sl

theorem SourceEvalList.toSteps_time {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {es : List (Expr F)} {vs : List V}
    {t sp : Nat} (h : SourceEvalList P env es vs t sp) {f : F}
    {base : List V} {frames : List (Frame P)}
    (sl : Slice P f (compileExprs es)) :
    ∃ n, n ≤ 2 * t ∧ Steps n
      { pc := some sl.startPC, values := base, env := env, frames := frames }
      { pc := some sl.exitPC, values := vs.reverse ++ base,
        env := env, frames := frames } :=
  sourceEvalList_time_sim h f base frames sl

theorem SourceFold.toSteps_time {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {body : Expr F} {index remaining : Nat}
    {acc out : V} {t sp : Nat}
    (h : SourceFold P env body index remaining acc out t sp)
    {f : F} {count init : Expr F} (ctx : FoldContext P f count init body)
    (henv : ctx.env = env) :
    ∃ n, n ≤ 2 * t ∧ Steps n (ctx.state index remaining acc) (ctx.done out) :=
  sourceFold_time_sim h f count init ctx henv

theorem SourceEval.mainBody_to_haltSteps_time {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {x : List Bool} {v : V} {t sp : Nat}
    (h : SourceEval P [bitsV x] (P.body P.main) v t sp) :
    ∃ n, n ≤ 2 * t + 1 ∧ Steps n (initialState P x)
      { pc := none, values := [v], env := [bitsV x], frames := [] } := by
  obtain ⟨n, hn, hbody⟩ := h.toSteps_time (base := []) (frames := []) (bodySlice P P.main)
  have hbody' : Steps n (initialState P x)
      { pc := some (bodySlice P P.main).exitPC,
        values := [v], env := [bitsV x], frames := [] } := by
    simpa [initialState, bodySlice_start_eq_entryPC] using hbody
  have hret : Steps 1
      { pc := some (bodySlice P P.main).exitPC,
        values := [v], env := [bitsV x], frames := [] }
      { pc := none, values := [v], env := [bitsV x], frames := [] } := by
    apply Steps.one
    simp [step, bodySlice_exit_fetch_ret]
  exact ⟨n + 1, by omega, Steps.trans hbody' hret⟩

theorem SourceEval.mainCall_to_haltSteps_time {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {x : List Bool} {v : V} {t sp : Nat}
    (h : SourceEval P [] (mainCall P x) v t sp) :
    ∃ n, n ≤ 2 * t + 1 ∧ Steps n (initialState P x)
      { pc := none, values := [v], env := [bitsV x], frames := [] } := by
  have hcall : SourceEval P [] (.call P.main [.lit (bitsV x)]) v t sp := by
    simpa [mainCall] using h
  cases hcall with
  | call hargs harity hbody =>
      cases hargs with
      | cons head tail =>
          cases head
          cases tail
          obtain ⟨n, hn, hsteps⟩ := hbody.mainBody_to_haltSteps_time
          exact ⟨n, by omega, hsteps⟩

end RegisterAutomata.PSpace.Lang
