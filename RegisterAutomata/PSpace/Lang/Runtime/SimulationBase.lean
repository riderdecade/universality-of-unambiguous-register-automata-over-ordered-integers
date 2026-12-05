import RegisterAutomata.PSpace.Lang.Runtime.VM
import RegisterAutomata.PSpace.Lang.BigStep

namespace RegisterAutomata.PSpace.Lang.Runtime

namespace Steps

theorem one {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {a b : State P} (h : step a = some b) : Steps 1 a b := by
  exact Steps.succ h (Steps.zero b)

theorem trans {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {n m : ℕ} {a b c : State P}
    (hab : Steps n a b) (hbc : Steps m b c) : Steps (n + m) a c := by
  induction hab with
  | zero => simpa using hbc
  | succ head tail ih =>
      have h := Steps.succ head (ih hbc)
      convert h using 1
      omega

end Steps

structure Slice {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (f : F) (code : List (Instr F)) where
  preCode : List (Instr F)
  postCode : List (Instr F)
  eq_code : functionCode P f = preCode ++ code ++ postCode
  postCode_ne : postCode ≠ []

def Slice.startPC {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {code : List (Instr F)}
    (sl : Slice P f code) : PC P :=
  ⟨f, ⟨sl.preCode.length, by
    rw [sl.eq_code]
    have hs : 0 < sl.postCode.length := by
      cases hpost : sl.postCode with
      | nil => exact (sl.postCode_ne hpost).elim
      | cons _ _ => simp
    simp only [List.length_append]
    omega⟩⟩

def Slice.exitPC {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {code : List (Instr F)}
    (sl : Slice P f code) : PC P :=
  ⟨f, ⟨(sl.preCode ++ code).length, by
    rw [sl.eq_code]
    have hs : 0 < sl.postCode.length := by
      cases hpost : sl.postCode with
      | nil => exact (sl.postCode_ne hpost).elim
      | cons _ _ => simp
    simp only [List.length_append]
    omega⟩⟩

theorem Slice.fetch_start {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {head : Instr F} {tail : List (Instr F)}
    (sl : Slice P f (head :: tail)) : fetch P sl.startPC = head := by
  simp [fetch, Slice.startPC, sl.eq_code]

theorem Slice.advance_start_length {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {head : Instr F} {tail : List (Instr F)}
    (sl : Slice P f (head :: tail)) :
    advance sl.startPC (head :: tail).length = some sl.exitPC := by
  have hpost : 0 < sl.postCode.length := by
    cases hpostCode : sl.postCode with
    | nil => exact (sl.postCode_ne hpostCode).elim
    | cons _ _ => simp
  have hpost_one : 1 ≤ sl.postCode.length := hpost
  simp [advance, Slice.startPC, Slice.exitPC, sl.eq_code, hpost_one]

def Slice.sub {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {code before inner after : List (Instr F)}
    (sl : Slice P f code) (hcode : code = before ++ inner ++ after) :
    Slice P f inner where
  preCode := sl.preCode ++ before
  postCode := after ++ sl.postCode
  eq_code := by
    calc
      functionCode P f = sl.preCode ++ code ++ sl.postCode := sl.eq_code
      _ = sl.preCode ++ (before ++ inner ++ after) ++ sl.postCode :=
        congrArg (fun xs => sl.preCode ++ xs ++ sl.postCode) hcode
      _ = (sl.preCode ++ before) ++ inner ++ (after ++ sl.postCode) := by
        simp only [List.append_assoc]
  postCode_ne := by
    simp [sl.postCode_ne]

theorem Slice.advance_sub_start {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {code before inner after : List (Instr F)}
    (sl : Slice P f code) (hcode : code = before ++ inner ++ after) :
    advance sl.startPC before.length = some (sl.sub hcode).startPC := by
  have hpost : 0 < sl.postCode.length := by
    cases hpostCode : sl.postCode with
    | nil => exact (sl.postCode_ne hpostCode).elim
    | cons _ _ => simp
  have hoffset : sl.preCode.length + before.length < (functionCode P f).length := by
    rw [sl.eq_code]
    have hlen := congrArg List.length hcode
    simp only [List.length_append] at hlen ⊢
    omega
  simp [advance, Slice.startPC, Slice.sub, hoffset]

theorem Slice.advance_sub_exit {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {code before inner after : List (Instr F)}
    (sl : Slice P f code) (hcode : code = before ++ inner ++ after) :
    advance sl.startPC (before.length + inner.length) =
      some (sl.sub hcode).exitPC := by
  have hpost : 0 < sl.postCode.length := by
    cases hpostCode : sl.postCode with
    | nil => exact (sl.postCode_ne hpostCode).elim
    | cons _ _ => simp
  have hoffset : sl.preCode.length + (before.length + inner.length) <
      (functionCode P f).length := by
    rw [sl.eq_code]
    have hlen := congrArg List.length hcode
    simp only [List.length_append] at hlen ⊢
    omega
  simp [advance, Slice.startPC, Slice.exitPC, Slice.sub, hoffset]

def bodySlice {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (f : F) : Slice P f (compileExpr (P.body f)) where
  preCode := []
  postCode := [.ret]
  eq_code := by simp [functionCode]
  postCode_ne := by simp

theorem simulate_var {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {env values : List V} {frames : List (Frame P)}
    {i : ℕ} {v : V} {t sp : ℕ}
    (h : SourceEval P env (.var i) v t sp)
    (sl : Slice P f (compileExpr (.var i))) :
    Steps 1
      { pc := some sl.startPC, values := values, env := env, frames := frames }
      { pc := some sl.exitPC, values := v :: values, env := env, frames := frames } := by
  cases h with
  | var hget =>
      have hfetch : fetch P sl.startPC = .load i := by
        simpa [compileExpr] using sl.fetch_start
      have hadvance : advance sl.startPC 1 = some sl.exitPC := by
        simpa [compileExpr] using sl.advance_start_length
      apply Steps.one
      simp [step, hfetch, hget, hadvance]

theorem simulate_lit {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {env values : List V} {frames : List (Frame P)}
    {v : V} {t sp : ℕ}
    (h : SourceEval P env (.lit v) v t sp)
    (sl : Slice P f (compileExpr (.lit v))) :
    Steps 1
      { pc := some sl.startPC, values := values, env := env, frames := frames }
      { pc := some sl.exitPC, values := v :: values, env := env, frames := frames } := by
  cases h
  have hfetch : fetch P sl.startPC = .pushLit v := by
    simpa [compileExpr] using sl.fetch_start
  have hadvance : advance sl.startPC 1 = some sl.exitPC := by
    simpa [compileExpr] using sl.advance_start_length
  apply Steps.one
  simp [step, hfetch, hadvance]

def exprsHeadSlice {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {e : Expr F} {es : List (Expr F)}
    (sl : Slice P f (compileExprs (e :: es))) : Slice P f (compileExpr e) :=
  sl.sub (before := []) (inner := compileExpr e) (after := compileExprs es)
    (by simp [compileExprs])

def exprsTailSlice {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {e : Expr F} {es : List (Expr F)}
    (sl : Slice P f (compileExprs (e :: es))) : Slice P f (compileExprs es) :=
  sl.sub (before := compileExpr e) (inner := compileExprs es) (after := [])
    (by simp [compileExprs])

def opArgsSlice {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {o : Op} {args : List (Expr F)}
    (sl : Slice P f (compileExpr (.op o args))) : Slice P f (compileExprs args) :=
  sl.sub (before := []) (inner := compileExprs args)
    (after := [.apply o args.length]) (by simp [compileExpr])

def opApplySlice {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {o : Op} {args : List (Expr F)}
    (sl : Slice P f (compileExpr (.op o args))) :
    Slice P f [.apply o args.length] :=
  sl.sub (before := compileExprs args) (inner := [.apply o args.length])
    (after := []) (by simp [compileExpr])

private theorem Slice.start_eq_exit_nil {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} (sl : Slice P f []) : sl.startPC = sl.exitPC := by
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    apply Fin.ext
    simp [Slice.startPC, Slice.exitPC]

private theorem exprsHeadSlice_start {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {e : Expr F} {es : List (Expr F)}
    (sl : Slice P f (compileExprs (e :: es))) :
    (exprsHeadSlice sl).startPC = sl.startPC := by
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    apply Fin.ext
    simp [exprsHeadSlice, Slice.startPC, Slice.sub]

private theorem exprsSlices_adjacent {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {e : Expr F} {es : List (Expr F)}
    (sl : Slice P f (compileExprs (e :: es))) :
    (exprsHeadSlice sl).exitPC = (exprsTailSlice sl).startPC := by
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    apply Fin.ext
    simp [exprsHeadSlice, exprsTailSlice, Slice.startPC, Slice.exitPC, Slice.sub]

private theorem exprsTailSlice_exit {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {e : Expr F} {es : List (Expr F)}
    (sl : Slice P f (compileExprs (e :: es))) :
    (exprsTailSlice sl).exitPC = sl.exitPC := by
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    apply Fin.ext
    simp [exprsTailSlice, Slice.exitPC, Slice.sub]

private theorem opArgsSlice_start {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {o : Op} {args : List (Expr F)}
    (sl : Slice P f (compileExpr (.op o args))) :
    (opArgsSlice sl).startPC = sl.startPC := by
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    apply Fin.ext
    simp [opArgsSlice, Slice.startPC, Slice.sub]

private theorem opSlices_adjacent {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {o : Op} {args : List (Expr F)}
    (sl : Slice P f (compileExpr (.op o args))) :
    (opArgsSlice sl).exitPC = (opApplySlice sl).startPC := by
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    apply Fin.ext
    simp [opArgsSlice, opApplySlice, Slice.startPC, Slice.exitPC, Slice.sub]

private theorem opApplySlice_exit {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {o : Op} {args : List (Expr F)}
    (sl : Slice P f (compileExpr (.op o args))) :
    (opApplySlice sl).exitPC = sl.exitPC := by
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    apply Fin.ext
    simp [opApplySlice, Slice.exitPC, Slice.sub, compileExpr]

private theorem pc_ext {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {a b : Fin (functionCode P f).length}
    (h : a.val = b.val) : (⟨f, a⟩ : PC P) = ⟨f, b⟩ := by
  apply Sigma.ext
  · rfl
  · exact heq_of_eq (Fin.ext h)

theorem simulate_exprs_nil {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {env base : List V} {frames : List (Frame P)}
    (sl : Slice P f (compileExprs [])) :
    Steps 0
      { pc := some sl.startPC, values := base, env := env, frames := frames }
      { pc := some sl.exitPC, values := base, env := env, frames := frames } := by
  have hpc : sl.startPC = sl.exitPC := by
    exact Slice.start_eq_exit_nil sl
  rw [← hpc]
  exact Steps.zero _

theorem simulate_exprs_cons {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {env base : List V} {frames : List (Frame P)}
    {e : Expr F} {es : List (Expr F)} {v : V} {vs : List V}
    (sl : Slice P f (compileExprs (e :: es)))
    (hhead : ∃ n, Steps n
      { pc := some (exprsHeadSlice sl).startPC,
        values := base, env := env, frames := frames }
      { pc := some (exprsHeadSlice sl).exitPC,
        values := v :: base, env := env, frames := frames })
    (htail : ∃ n, Steps n
      { pc := some (exprsTailSlice sl).startPC,
        values := v :: base, env := env, frames := frames }
      { pc := some (exprsTailSlice sl).exitPC,
        values := vs.reverse ++ (v :: base), env := env, frames := frames }) :
    ∃ n, Steps n
      { pc := some sl.startPC, values := base, env := env, frames := frames }
      { pc := some sl.exitPC, values := (v :: vs).reverse ++ base,
        env := env, frames := frames } := by
  obtain ⟨n, hhead⟩ := hhead
  obtain ⟨m, htail⟩ := htail
  rw [exprsHeadSlice_start sl] at hhead
  rw [← exprsSlices_adjacent sl] at htail
  have hsteps := Steps.trans hhead htail
  rw [exprsTailSlice_exit sl] at hsteps
  refine ⟨n + m, ?_⟩
  simpa using hsteps

theorem simulate_op {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {env base : List V} {frames : List (Frame P)}
    {o : Op} {args : List (Expr F)} {values : List V} {v : V} {t sp : ℕ}
    (hargs : SourceEvalList P env args values t sp)
    (hop : evalOp o values = some v)
    (sl : Slice P f (compileExpr (.op o args)))
    (hsteps : ∃ n, Steps n
      { pc := some (opArgsSlice sl).startPC,
        values := base, env := env, frames := frames }
      { pc := some (opArgsSlice sl).exitPC,
        values := values.reverse ++ base, env := env, frames := frames }) :
    ∃ n, Steps n
      { pc := some sl.startPC, values := base, env := env, frames := frames }
      { pc := some sl.exitPC, values := v :: base, env := env, frames := frames } := by
  obtain ⟨n, hsteps⟩ := hsteps
  rw [opArgsSlice_start sl] at hsteps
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
  rw [← opSlices_adjacent sl] at happly
  have hall := Steps.trans hsteps happly
  rw [opApplySlice_exit sl] at hall
  exact ⟨n + 1, hall⟩

end RegisterAutomata.PSpace.Lang.Runtime
