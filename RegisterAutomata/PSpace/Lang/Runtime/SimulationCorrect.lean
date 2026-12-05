import RegisterAutomata.PSpace.Lang.Runtime.SimulationBase
import RegisterAutomata.PSpace.Lang.Runtime.SimulationControl
import RegisterAutomata.PSpace.Lang.Runtime.SimulationCall
import RegisterAutomata.PSpace.Lang.Runtime.SimulationFold

namespace RegisterAutomata.PSpace.Lang.Runtime

def EvalSim {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (env : List V) (e : Expr F) (v : V) : Prop :=
  ∀ (f : F) (base : List V) (frames : List (Frame P))
    (sl : Slice P f (compileExpr e)),
    ∃ n, Steps n
      { pc := some sl.startPC, values := base, env := env, frames := frames }
      { pc := some sl.exitPC, values := v :: base, env := env, frames := frames }

def ListSim {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (env : List V) (es : List (Expr F)) (vs : List V) : Prop :=
  ∀ (f : F) (base : List V) (frames : List (Frame P))
    (sl : Slice P f (compileExprs es)),
    ∃ n, Steps n
      { pc := some sl.startPC, values := base, env := env, frames := frames }
      { pc := some sl.exitPC, values := vs.reverse ++ base,
        env := env, frames := frames }

def FoldSim {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (env : List V) (body : Expr F)
    (index remaining : ℕ) (acc out : V) : Prop :=
  ∀ (f : F) (count init : Expr F) (ctx : FoldContext P f count init body),
    ctx.env = env →
    ∃ n, Steps n (ctx.state index remaining acc) (ctx.done out)

private theorem evalSim_var {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {i : ℕ} {v : V}
    (hget : env[i]? = some v) : EvalSim P env (.var i) v := by
  intro f base frames sl
  exact ⟨1, simulate_var (SourceEval.var hget) sl⟩

private theorem evalSim_lit {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {v : V} : EvalSim P env (.lit v) v := by
  intro f base frames sl
  exact ⟨1, simulate_lit SourceEval.lit sl⟩

private theorem evalSim_op {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {o : Op} {args : List (Expr F)}
    {values : List V} {v : V} {t sp : ℕ}
    (hargs : SourceEvalList P env args values t sp)
    (hop : evalOp o values = some v)
    (ihargs : ListSim P env args values) : EvalSim P env (.op o args) v := by
  intro f base frames sl
  exact simulate_op hargs hop sl (ihargs f base frames (opArgsSlice sl))

private theorem evalSim_iteTrue {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {c yes no : Expr F} {v : V}
    (ihc : EvalSim P env c (.nat 1)) (ihy : EvalSim P env yes v) :
    EvalSim P env (.ite c yes no) v := by
  intro f base frames sl
  exact simulate_ite_true sl
    (ihc f base frames (iteCondSlice sl))
    (ihy f base frames (iteYesSlice sl))

private theorem evalSim_iteFalse {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {c yes no : Expr F} {v : V}
    (ihc : EvalSim P env c (.nat 0)) (ihn : EvalSim P env no v) :
    EvalSim P env (.ite c yes no) v := by
  intro f base frames sl
  exact simulate_ite_false sl
    (ihc f base frames (iteCondSlice sl))
    (ihn f base frames (iteNoSlice sl))

private theorem evalSim_let {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {value body : Expr F} {a v : V}
    (iha : EvalSim P env value a) (ihb : EvalSim P (a :: env) body v) :
    EvalSim P env (.letE value body) v := by
  intro f base frames sl
  exact simulate_let sl
    (iha f base frames (letValueSlice sl))
    (ihb f base (.letE env :: frames) (letBodySlice sl))

private theorem evalSim_call {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {fn : F} {args : List (Expr F)}
    {values : List V} {v : V} {ta sa : ℕ}
    (hargs : SourceEvalList P env args values ta sa)
    (harity : values.length = P.arity fn)
    (ihargs : ListSim P env args values)
    (ihbody : EvalSim P values (P.body fn) v) :
    EvalSim P env (.call fn args) v := by
  intro f base frames sl
  exact simulate_call hargs harity sl
    (ihargs f base frames (callArgsSlice sl))
    (ihbody fn base (.call sl.exitPC env :: frames) (bodySlice P fn))

private theorem evalSim_fold {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {count init body : Expr F}
    {n : ℕ} {acc v : V}
    (ihcount : EvalSim P env count (.nat n))
    (ihinit : EvalSim P env init acc)
    (ihfold : FoldSim P env body 0 n acc v) :
    EvalSim P env (.fold count init body) v := by
  intro f base frames sl
  let ctx : FoldContext P f count init body :=
    { sl := sl, env := env, base := base, frames := frames }
  exact simulate_fold ctx
    (ihcount f base frames (foldCountSlice sl))
    (ihinit f (.nat n :: base) frames (foldInitialSlice sl))
    (ihfold f count init ctx rfl)

private theorem listSim_nil {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} : ListSim P env [] [] := by
  intro f base frames sl
  exact ⟨0, simulate_exprs_nil sl⟩

private theorem listSim_cons {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {e : Expr F} {es : List (Expr F)}
    {v : V} {vs : List V}
    (ihhead : EvalSim P env e v) (ihtail : ListSim P env es vs) :
    ListSim P env (e :: es) (v :: vs) := by
  intro f base frames sl
  exact simulate_exprs_cons sl
    (ihhead f base frames (exprsHeadSlice sl))
    (ihtail f (v :: base) frames (exprsTailSlice sl))

private theorem foldSim_zero {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {body : Expr F} {index : ℕ} {acc : V} :
    FoldSim P env body index 0 acc acc := by
  intro f count init ctx henv
  exact ⟨0, simulate_fold_zero ctx index acc⟩

private theorem foldSim_succ {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {body : Expr F} {index n : ℕ}
    {acc next out : V}
    (ihstep : EvalSim P ([.nat index, acc] ++ env) body next)
    (ihrest : FoldSim P env body (index + 1) n next out) :
    FoldSim P env body index (n + 1) acc out := by
  intro f count init ctx henv
  cases n with
  | zero =>
      have hbody := ihstep f ctx.base (.fold index 1 ctx.env :: ctx.frames)
        (foldBodySlice ctx.sl)
      rw [← henv] at hbody
      exact simulate_fold_succ_final ctx
        hbody
        (ihrest f count init ctx henv)
  | succ n =>
      have hbody := ihstep f ctx.base (.fold index (n + 2) ctx.env :: ctx.frames)
        (foldBodySlice ctx.sl)
      rw [← henv] at hbody
      exact simulate_fold_succ_continue ctx
        hbody
        (ihrest f count init ctx henv)

private theorem sourceEval_sim {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {e : Expr F} {v : V} {t sp : ℕ}
    (h : SourceEval P env e v t sp) : EvalSim P env e v := by
  exact SourceEval.rec
    (motive_1 := fun env e v _ _ _ => EvalSim P env e v)
    (motive_2 := fun env es vs _ _ _ => ListSim P env es vs)
    (motive_3 := fun env body i n acc out _ _ _ => FoldSim P env body i n acc out)
    (fun hget => evalSim_var hget)
    (evalSim_lit)
    (fun hargs hop ihargs => evalSim_op hargs hop ihargs)
    (fun _ _ ihc ihy => evalSim_iteTrue ihc ihy)
    (fun _ _ ihc ihn => evalSim_iteFalse ihc ihn)
    (fun _ _ iha ihb => evalSim_let iha ihb)
    (fun hargs harity _ ihargs ihbody => evalSim_call hargs harity ihargs ihbody)
    (fun _ _ _ ihcount ihinit ihfold => evalSim_fold ihcount ihinit ihfold)
    (listSim_nil)
    (fun _ _ ihhead ihtail => listSim_cons ihhead ihtail)
    (foldSim_zero)
    (fun _ _ ihstep ihrest => foldSim_succ ihstep ihrest)
    h

private theorem sourceEvalList_sim {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {es : List (Expr F)} {vs : List V} {t sp : ℕ}
    (h : SourceEvalList P env es vs t sp) : ListSim P env es vs := by
  exact SourceEvalList.rec
    (motive_1 := fun env e v _ _ _ => EvalSim P env e v)
    (motive_2 := fun env es vs _ _ _ => ListSim P env es vs)
    (motive_3 := fun env body i n acc out _ _ _ => FoldSim P env body i n acc out)
    (fun hget => evalSim_var hget)
    (evalSim_lit)
    (fun hargs hop ihargs => evalSim_op hargs hop ihargs)
    (fun _ _ ihc ihy => evalSim_iteTrue ihc ihy)
    (fun _ _ ihc ihn => evalSim_iteFalse ihc ihn)
    (fun _ _ iha ihb => evalSim_let iha ihb)
    (fun hargs harity _ ihargs ihbody => evalSim_call hargs harity ihargs ihbody)
    (fun _ _ _ ihcount ihinit ihfold => evalSim_fold ihcount ihinit ihfold)
    (listSim_nil)
    (fun _ _ ihhead ihtail => listSim_cons ihhead ihtail)
    (foldSim_zero)
    (fun _ _ ihstep ihrest => foldSim_succ ihstep ihrest)
    h

private theorem sourceFold_sim {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {body : Expr F} {index remaining : ℕ}
    {acc out : V} {t sp : ℕ}
    (h : SourceFold P env body index remaining acc out t sp) :
    FoldSim P env body index remaining acc out := by
  exact SourceFold.rec
    (motive_1 := fun env e v _ _ _ => EvalSim P env e v)
    (motive_2 := fun env es vs _ _ _ => ListSim P env es vs)
    (motive_3 := fun env body i n acc out _ _ _ => FoldSim P env body i n acc out)
    (fun hget => evalSim_var hget)
    (evalSim_lit)
    (fun hargs hop ihargs => evalSim_op hargs hop ihargs)
    (fun _ _ ihc ihy => evalSim_iteTrue ihc ihy)
    (fun _ _ ihc ihn => evalSim_iteFalse ihc ihn)
    (fun _ _ iha ihb => evalSim_let iha ihb)
    (fun hargs harity _ ihargs ihbody => evalSim_call hargs harity ihargs ihbody)
    (fun _ _ _ ihcount ihinit ihfold => evalSim_fold ihcount ihinit ihfold)
    (listSim_nil)
    (fun _ _ ihhead ihtail => listSim_cons ihhead ihtail)
    (foldSim_zero)
    (fun _ _ ihstep ihrest => foldSim_succ ihstep ihrest)
    h

end RegisterAutomata.PSpace.Lang.Runtime

namespace RegisterAutomata.PSpace.Lang

open Runtime

theorem SourceEval.toSteps {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {e : Expr F} {v : V} {t sp : ℕ}
    (h : SourceEval P env e v t sp) {f : F} {base : List V}
    {frames : List (Frame P)} (sl : Slice P f (compileExpr e)) :
    ∃ n, Steps n
      { pc := some sl.startPC, values := base, env := env, frames := frames }
      { pc := some sl.exitPC, values := v :: base, env := env, frames := frames } :=
  sourceEval_sim h f base frames sl

theorem SourceEvalList.toSteps {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {es : List (Expr F)} {vs : List V} {t sp : ℕ}
    (h : SourceEvalList P env es vs t sp) {f : F} {base : List V}
    {frames : List (Frame P)} (sl : Slice P f (compileExprs es)) :
    ∃ n, Steps n
      { pc := some sl.startPC, values := base, env := env, frames := frames }
      { pc := some sl.exitPC, values := vs.reverse ++ base,
        env := env, frames := frames } :=
  sourceEvalList_sim h f base frames sl

theorem SourceFold.toSteps {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {body : Expr F} {index remaining : ℕ}
    {acc out : V} {t sp : ℕ}
    (h : SourceFold P env body index remaining acc out t sp)
    {f : F} {count init : Expr F} (ctx : FoldContext P f count init body)
    (henv : ctx.env = env) :
    ∃ n, Steps n (ctx.state index remaining acc) (ctx.done out) :=
  sourceFold_sim h f count init ctx henv

end RegisterAutomata.PSpace.Lang
