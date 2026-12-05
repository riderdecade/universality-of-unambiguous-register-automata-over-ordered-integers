import RegisterAutomata.PSpace.Lang.Runtime.SimulationBase
import RegisterAutomata.PSpace.Lang.BigStep

namespace RegisterAutomata.PSpace.Lang.Runtime

def foldCountSlice {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (sl : Slice P f (compileExpr (.fold count init body))) :
    Slice P f (compileExpr count) :=
  sl.sub (before := []) (inner := compileExpr count)
    (after := compileExpr init ++ [.foldInit ((compileExpr body).length + 2)] ++
      compileExpr body ++ [.foldNext (compileExpr body).length])
    (by simp [compileExpr, List.append_assoc])

def foldInitialSlice {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (sl : Slice P f (compileExpr (.fold count init body))) :
    Slice P f (compileExpr init) :=
  sl.sub (before := compileExpr count) (inner := compileExpr init)
    (after := [.foldInit ((compileExpr body).length + 2)] ++
      compileExpr body ++ [.foldNext (compileExpr body).length])
    (by simp [compileExpr, List.append_assoc])

def foldInitInstrSlice {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (sl : Slice P f (compileExpr (.fold count init body))) :
    Slice P f [.foldInit ((compileExpr body).length + 2)] :=
  sl.sub (before := compileExpr count ++ compileExpr init)
    (inner := [.foldInit ((compileExpr body).length + 2)])
    (after := compileExpr body ++ [.foldNext (compileExpr body).length])
    (by simp [compileExpr, List.append_assoc])

def foldBodySlice {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (sl : Slice P f (compileExpr (.fold count init body))) :
    Slice P f (compileExpr body) :=
  sl.sub
    (before := compileExpr count ++ compileExpr init ++
      [.foldInit ((compileExpr body).length + 2)])
    (inner := compileExpr body)
    (after := [.foldNext (compileExpr body).length])
    (by simp [compileExpr, List.append_assoc])

def foldNextSlice {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (sl : Slice P f (compileExpr (.fold count init body))) :
    Slice P f [.foldNext (compileExpr body).length] :=
  sl.sub
    (before := compileExpr count ++ compileExpr init ++
      [.foldInit ((compileExpr body).length + 2)] ++ compileExpr body)
    (inner := [.foldNext (compileExpr body).length]) (after := [])
    (by simp [compileExpr, List.append_assoc])

private theorem pc_ext {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {a b : Fin (functionCode P f).length}
    (h : a.val = b.val) : (⟨f, a⟩ : PC P) = ⟨f, b⟩ := by
  apply Sigma.ext
  · rfl
  · exact heq_of_eq (Fin.ext h)

theorem foldCount_start {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (sl : Slice P f (compileExpr (.fold count init body))) :
    (foldCountSlice sl).startPC = sl.startPC := by
  apply pc_ext
  simp [foldCountSlice, Slice.sub]

theorem foldCount_initial {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (sl : Slice P f (compileExpr (.fold count init body))) :
    (foldCountSlice sl).exitPC = (foldInitialSlice sl).startPC := by
  apply pc_ext
  simp [foldCountSlice, foldInitialSlice, Slice.sub]

theorem foldInitial_initInstr {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (sl : Slice P f (compileExpr (.fold count init body))) :
    (foldInitialSlice sl).exitPC = (foldInitInstrSlice sl).startPC := by
  apply pc_ext
  simp [foldInitialSlice, foldInitInstrSlice, Slice.sub]

theorem foldInitInstr_body {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (sl : Slice P f (compileExpr (.fold count init body))) :
    (foldInitInstrSlice sl).exitPC = (foldBodySlice sl).startPC := by
  apply pc_ext
  simp [foldInitInstrSlice, foldBodySlice, Slice.sub]

theorem foldBody_next {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (sl : Slice P f (compileExpr (.fold count init body))) :
    (foldBodySlice sl).exitPC = (foldNextSlice sl).startPC := by
  apply pc_ext
  simp [foldBodySlice, foldNextSlice, Slice.sub]

theorem foldNext_exit {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (sl : Slice P f (compileExpr (.fold count init body))) :
    (foldNextSlice sl).exitPC = sl.exitPC := by
  apply pc_ext
  simp [foldNextSlice, Slice.sub, compileExpr]

theorem foldInit_zero_advance {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (sl : Slice P f (compileExpr (.fold count init body))) :
    advance (foldInitInstrSlice sl).startPC ((compileExpr body).length + 2) =
      some sl.exitPC := by
  have hpost : 0 < sl.postCode.length := by
    cases hp : sl.postCode with
    | nil => exact (sl.postCode_ne hp).elim
    | cons _ _ => simp
  (simp [advance, foldInitInstrSlice, Slice.startPC, Slice.exitPC, Slice.sub,
    sl.eq_code, compileExpr, List.append_assoc]; omega)

theorem foldInit_positive_advance {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (sl : Slice P f (compileExpr (.fold count init body))) :
    advance (foldInitInstrSlice sl).startPC 1 =
      some (foldBodySlice sl).startPC := by
  have hadvance : advance (foldInitInstrSlice sl).startPC 1 =
      some (foldInitInstrSlice sl).exitPC := by
    simpa using (foldInitInstrSlice sl).advance_start_length
  simpa [foldInitInstr_body sl] using hadvance

theorem foldNext_final_advance {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (sl : Slice P f (compileExpr (.fold count init body))) :
    advance (foldNextSlice sl).startPC 1 = some sl.exitPC := by
  have hadvance : advance (foldNextSlice sl).startPC 1 =
      some (foldNextSlice sl).exitPC := by
    simpa using (foldNextSlice sl).advance_start_length
  simpa [foldNext_exit sl] using hadvance

theorem foldNext_continue_retreat {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (sl : Slice P f (compileExpr (.fold count init body))) :
    retreat (foldNextSlice sl).startPC (compileExpr body).length =
      some (foldBodySlice sl).startPC := by
  (simp [retreat, foldNextSlice, foldBodySlice, Slice.startPC, Slice.sub,
    List.append_assoc]; omega)

structure FoldContext {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (f : F) (count init body : Expr F) where
  sl : Slice P f (compileExpr (.fold count init body))
  env : List V
  base : List V
  frames : List (Frame P)

def FoldContext.done {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (ctx : FoldContext P f count init body) (acc : V) : State P :=
  { pc := some ctx.sl.exitPC, values := acc :: ctx.base,
    env := ctx.env, frames := ctx.frames }

def FoldContext.state {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (ctx : FoldContext P f count init body) (index remaining : ℕ) (acc : V) : State P :=
  match remaining with
  | 0 => ctx.done acc
  | n + 1 =>
      { pc := some (foldBodySlice ctx.sl).startPC,
        values := ctx.base,
        env := [.nat index, acc] ++ ctx.env,
        frames := .fold index (n + 1) ctx.env :: ctx.frames }

@[simp] theorem FoldContext.state_zero {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (ctx : FoldContext P f count init body) (index : ℕ) (acc : V) :
    ctx.state index 0 acc = ctx.done acc :=
  rfl

theorem simulate_fold_zero {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (ctx : FoldContext P f count init body) (index : ℕ) (acc : V) :
    Steps 0 (ctx.state index 0 acc) (ctx.done acc) := by
  exact Steps.zero _

theorem simulate_fold_init_zero {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (ctx : FoldContext P f count init body) (acc : V) :
    Steps 1
      { pc := some (foldInitInstrSlice ctx.sl).startPC,
        values := acc :: .nat 0 :: ctx.base,
        env := ctx.env, frames := ctx.frames }
      (ctx.done acc) := by
  have hfetch : fetch P (foldInitInstrSlice ctx.sl).startPC =
      .foldInit ((compileExpr body).length + 2) := by
    simpa using (foldInitInstrSlice ctx.sl).fetch_start
  apply Steps.one
  simp [step, hfetch, foldInit_zero_advance ctx.sl, FoldContext.done]

theorem simulate_fold_init_positive {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (ctx : FoldContext P f count init body) (n : ℕ) (acc : V) :
    Steps 1
      { pc := some (foldInitInstrSlice ctx.sl).startPC,
        values := acc :: .nat (n + 1) :: ctx.base,
        env := ctx.env, frames := ctx.frames }
      (ctx.state 0 (n + 1) acc) := by
  have hfetch : fetch P (foldInitInstrSlice ctx.sl).startPC =
      .foldInit ((compileExpr body).length + 2) := by
    simpa using (foldInitInstrSlice ctx.sl).fetch_start
  apply Steps.one
  simp [step, hfetch, foldInit_positive_advance ctx.sl, FoldContext.state]

theorem simulate_fold_next_final {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (ctx : FoldContext P f count init body) (index : ℕ) (acc result : V) :
    Steps 1
      { pc := some (foldNextSlice ctx.sl).startPC,
        values := result :: ctx.base,
        env := [.nat index, acc] ++ ctx.env,
        frames := .fold index 1 ctx.env :: ctx.frames }
      (ctx.done result) := by
  have hfetch : fetch P (foldNextSlice ctx.sl).startPC =
      .foldNext (compileExpr body).length := by
    simpa using (foldNextSlice ctx.sl).fetch_start
  apply Steps.one
  simp [step, hfetch, foldNext_final_advance ctx.sl, FoldContext.done]

theorem simulate_fold_next_continue {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (ctx : FoldContext P f count init body) (index n : ℕ) (acc result : V) :
    Steps 1
      { pc := some (foldNextSlice ctx.sl).startPC,
        values := result :: ctx.base,
        env := [.nat index, acc] ++ ctx.env,
        frames := .fold index (n + 2) ctx.env :: ctx.frames }
      (ctx.state (index + 1) (n + 1) result) := by
  have hfetch : fetch P (foldNextSlice ctx.sl).startPC =
      .foldNext (compileExpr body).length := by
    simpa using (foldNextSlice ctx.sl).fetch_start
  apply Steps.one
  simp [step, hfetch, foldNext_continue_retreat ctx.sl, FoldContext.state]

theorem simulate_fold_succ_final {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (ctx : FoldContext P f count init body) {index : ℕ} {acc next out : V}
    (hbody : ∃ k, Steps k (ctx.state index 1 acc)
      { pc := some (foldBodySlice ctx.sl).exitPC,
        values := next :: ctx.base,
        env := [.nat index, acc] ++ ctx.env,
        frames := .fold index 1 ctx.env :: ctx.frames })
    (hrest : ∃ k, Steps k (ctx.state (index + 1) 0 next) (ctx.done out)) :
    ∃ k, Steps k (ctx.state index 1 acc) (ctx.done out) := by
  obtain ⟨nb, hbody⟩ := hbody
  obtain ⟨nr, hrest⟩ := hrest
  have hnext := simulate_fold_next_final ctx index acc next
  rw [foldBody_next ctx.sl] at hbody
  have hrest' : Steps nr (ctx.done next) (ctx.done out) := by
    simpa using hrest
  exact ⟨_, Steps.trans (Steps.trans hbody hnext) hrest'⟩

theorem simulate_fold_succ_continue {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (ctx : FoldContext P f count init body) {index n : ℕ} {acc next out : V}
    (hbody : ∃ k, Steps k (ctx.state index (n + 2) acc)
      { pc := some (foldBodySlice ctx.sl).exitPC,
        values := next :: ctx.base,
        env := [.nat index, acc] ++ ctx.env,
        frames := .fold index (n + 2) ctx.env :: ctx.frames })
    (hrest : ∃ k, Steps k (ctx.state (index + 1) (n + 1) next) (ctx.done out)) :
    ∃ k, Steps k (ctx.state index (n + 2) acc) (ctx.done out) := by
  obtain ⟨nb, hbody⟩ := hbody
  obtain ⟨nr, hrest⟩ := hrest
  have hnext := simulate_fold_next_continue ctx index n acc next
  rw [foldBody_next ctx.sl] at hbody
  exact ⟨_, Steps.trans (Steps.trans hbody hnext) hrest⟩

theorem simulate_fold {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {count init body : Expr F}
    (ctx : FoldContext P f count init body) {n : ℕ} {acc out : V}
    (hcount : ∃ k, Steps k
      { pc := some (foldCountSlice ctx.sl).startPC,
        values := ctx.base, env := ctx.env, frames := ctx.frames }
      { pc := some (foldCountSlice ctx.sl).exitPC,
        values := .nat n :: ctx.base, env := ctx.env, frames := ctx.frames })
    (hinit : ∃ k, Steps k
      { pc := some (foldInitialSlice ctx.sl).startPC,
        values := .nat n :: ctx.base, env := ctx.env, frames := ctx.frames }
      { pc := some (foldInitialSlice ctx.sl).exitPC,
        values := acc :: .nat n :: ctx.base, env := ctx.env, frames := ctx.frames })
    (hfold : ∃ k, Steps k (ctx.state 0 n acc) (ctx.done out)) :
    ∃ k, Steps k
      { pc := some ctx.sl.startPC,
        values := ctx.base, env := ctx.env, frames := ctx.frames }
      (ctx.done out) := by
  obtain ⟨nc, hcount⟩ := hcount
  obtain ⟨ni, hinit⟩ := hinit
  obtain ⟨nf, hfold⟩ := hfold
  rw [foldCount_start ctx.sl] at hcount
  rw [← foldCount_initial ctx.sl] at hinit
  cases n with
  | zero =>
      have hstart := simulate_fold_init_zero ctx acc
      rw [← foldInitial_initInstr ctx.sl] at hstart
      exact ⟨_, Steps.trans (Steps.trans (Steps.trans hcount hinit) hstart) hfold⟩
  | succ n =>
      have hstart := simulate_fold_init_positive ctx n acc
      rw [← foldInitial_initInstr ctx.sl] at hstart
      exact ⟨_, Steps.trans (Steps.trans (Steps.trans hcount hinit) hstart) hfold⟩

end RegisterAutomata.PSpace.Lang.Runtime
