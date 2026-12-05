import RegisterAutomata.PSpace.Lang.Runtime.SimulationBase

namespace RegisterAutomata.PSpace.Lang.Runtime

private theorem pc_ext {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {a b : Fin (functionCode P f).length}
    (h : a.val = b.val) : (⟨f, a⟩ : PC P) = ⟨f, b⟩ := by
  apply Sigma.ext
  · rfl
  · exact heq_of_eq (Fin.ext h)

def callArgsSlice {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {caller fn : F} {args : List (Expr F)}
    (sl : Slice P caller (compileExpr (.call fn args))) : Slice P caller (compileExprs args) :=
  sl.sub (before := []) (inner := compileExprs args)
    (after := [.call fn args.length]) (by simp [compileExpr])

def callInstrSlice {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {caller fn : F} {args : List (Expr F)}
    (sl : Slice P caller (compileExpr (.call fn args))) :
    Slice P caller [.call fn args.length] :=
  sl.sub (before := compileExprs args) (inner := [.call fn args.length])
    (after := []) (by simp [compileExpr])

private theorem callArgs_start {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {caller fn : F} {args : List (Expr F)}
    (sl : Slice P caller (compileExpr (.call fn args))) :
    (callArgsSlice sl).startPC = sl.startPC := by
  apply pc_ext
  simp [callArgsSlice, Slice.sub]

private theorem callArgs_instr {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {caller fn : F} {args : List (Expr F)}
    (sl : Slice P caller (compileExpr (.call fn args))) :
    (callArgsSlice sl).exitPC = (callInstrSlice sl).startPC := by
  apply pc_ext
  simp [callArgsSlice, callInstrSlice, Slice.sub]

private theorem callInstr_exit {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {caller fn : F} {args : List (Expr F)}
    (sl : Slice P caller (compileExpr (.call fn args))) :
    (callInstrSlice sl).exitPC = sl.exitPC := by
  apply pc_ext
  simp [callInstrSlice, Slice.sub, compileExpr]

theorem bodySlice_start_eq_entryPC {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (fn : F) : (bodySlice P fn).startPC = entryPC P fn := by
  apply pc_ext
  simp [bodySlice]

theorem bodySlice_exit_fetch_ret {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (fn : F) : fetch P (bodySlice P fn).exitPC = .ret := by
  simp [fetch, bodySlice, Slice.exitPC, functionCode]

theorem simulate_call {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {caller fn : F} {env base : List V} {frames : List (Frame P)}
    {args : List (Expr F)} {values : List V} {v : V} {t sp : ℕ}
    (hargs : SourceEvalList P env args values t sp)
    (harity : values.length = P.arity fn)
    (sl : Slice P caller (compileExpr (.call fn args)))
    (ha : ∃ n, Steps n
      { pc := some (callArgsSlice sl).startPC,
        values := base, env := env, frames := frames }
      { pc := some (callArgsSlice sl).exitPC,
        values := values.reverse ++ base, env := env, frames := frames })
    (hb : ∃ n, Steps n
      { pc := some (bodySlice P fn).startPC,
        values := base, env := values, frames := .call sl.exitPC env :: frames }
      { pc := some (bodySlice P fn).exitPC,
        values := v :: base, env := values, frames := .call sl.exitPC env :: frames }) :
    ∃ n, Steps n
      { pc := some sl.startPC, values := base, env := env, frames := frames }
      { pc := some sl.exitPC, values := v :: base, env := env, frames := frames } := by
  obtain ⟨na, ha⟩ := ha
  obtain ⟨nb, hb⟩ := hb
  rw [callArgs_start sl] at ha
  have hlen : args.length = values.length := SourceEvalList.length_eq hargs
  have hfetchCall : fetch P (callInstrSlice sl).startPC = .call fn args.length := by
    simpa using (callInstrSlice sl).fetch_start
  have hadvanceCall : advance (callInstrSlice sl).startPC 1 =
      some (callInstrSlice sl).exitPC := by
    simpa using (callInstrSlice sl).advance_start_length
  have htake : takeArgs args.length (values.reverse ++ base) = some (values, base) := by
    rw [hlen]
    exact takeArgs_reverse_append values base
  have hcall : Steps 1
      { pc := some (callInstrSlice sl).startPC,
        values := values.reverse ++ base, env := env, frames := frames }
      { pc := some (bodySlice P fn).startPC,
        values := base, env := values, frames := .call sl.exitPC env :: frames } := by
    apply Steps.one
    simp only [step, hfetchCall]
    rw [htake]
    simp [harity, hadvanceCall, callInstr_exit sl, bodySlice_start_eq_entryPC]
  rw [← callArgs_instr sl] at hcall
  have hret : Steps 1
      { pc := some (bodySlice P fn).exitPC,
        values := v :: base, env := values, frames := .call sl.exitPC env :: frames }
      { pc := some sl.exitPC,
        values := v :: base, env := env, frames := frames } := by
    apply Steps.one
    simp [step, bodySlice_exit_fetch_ret]
  exact ⟨_, Steps.trans (Steps.trans (Steps.trans ha hcall) hb) hret⟩

end RegisterAutomata.PSpace.Lang.Runtime
