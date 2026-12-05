import RegisterAutomata.PSpace.Lang.Runtime.SimulationBase

namespace RegisterAutomata.PSpace.Lang.Runtime

private theorem pc_ext {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {a b : Fin (functionCode P f).length}
    (h : a.val = b.val) : (⟨f, a⟩ : PC P) = ⟨f, b⟩ := by
  apply Sigma.ext
  · rfl
  · exact heq_of_eq (Fin.ext h)

def iteCondSlice {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {c yes no : Expr F}
    (sl : Slice P f (compileExpr (.ite c yes no))) : Slice P f (compileExpr c) :=
  sl.sub (before := []) (inner := compileExpr c)
    (after := [.branch ((compileExpr yes).length + 2)] ++ compileExpr yes ++
      [.jump ((compileExpr no).length + 1)] ++ compileExpr no)
    (by simp [compileExpr, List.append_assoc])

def iteBranchSlice {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {c yes no : Expr F}
    (sl : Slice P f (compileExpr (.ite c yes no))) :
    Slice P f [.branch ((compileExpr yes).length + 2)] :=
  sl.sub (before := compileExpr c)
    (inner := [.branch ((compileExpr yes).length + 2)])
    (after := compileExpr yes ++ [.jump ((compileExpr no).length + 1)] ++ compileExpr no)
    (by simp [compileExpr, List.append_assoc])

def iteYesSlice {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {c yes no : Expr F}
    (sl : Slice P f (compileExpr (.ite c yes no))) : Slice P f (compileExpr yes) :=
  sl.sub (before := compileExpr c ++ [.branch ((compileExpr yes).length + 2)])
    (inner := compileExpr yes)
    (after := [.jump ((compileExpr no).length + 1)] ++ compileExpr no)
    (by simp [compileExpr, List.append_assoc])

def iteJumpSlice {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {c yes no : Expr F}
    (sl : Slice P f (compileExpr (.ite c yes no))) :
    Slice P f [.jump ((compileExpr no).length + 1)] :=
  sl.sub
    (before := compileExpr c ++ [.branch ((compileExpr yes).length + 2)] ++ compileExpr yes)
    (inner := [.jump ((compileExpr no).length + 1)]) (after := compileExpr no)
    (by simp [compileExpr, List.append_assoc])

def iteNoSlice {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {c yes no : Expr F}
    (sl : Slice P f (compileExpr (.ite c yes no))) : Slice P f (compileExpr no) :=
  sl.sub
    (before := compileExpr c ++ [.branch ((compileExpr yes).length + 2)] ++
      compileExpr yes ++ [.jump ((compileExpr no).length + 1)])
    (inner := compileExpr no) (after := [])
    (by simp [compileExpr, List.append_assoc])

def letValueSlice {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {value body : Expr F}
    (sl : Slice P f (compileExpr (.letE value body))) : Slice P f (compileExpr value) :=
  sl.sub (before := []) (inner := compileExpr value)
    (after := [.enterLet] ++ compileExpr body ++ [.exitLet])
    (by simp [compileExpr, List.append_assoc])

def letEnterSlice {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {value body : Expr F}
    (sl : Slice P f (compileExpr (.letE value body))) : Slice P f [.enterLet] :=
  sl.sub (before := compileExpr value) (inner := [.enterLet])
    (after := compileExpr body ++ [.exitLet])
    (by simp [compileExpr, List.append_assoc])

def letBodySlice {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {value body : Expr F}
    (sl : Slice P f (compileExpr (.letE value body))) : Slice P f (compileExpr body) :=
  sl.sub (before := compileExpr value ++ [.enterLet]) (inner := compileExpr body)
    (after := [.exitLet]) (by simp [compileExpr, List.append_assoc])

def letExitSlice {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {value body : Expr F}
    (sl : Slice P f (compileExpr (.letE value body))) : Slice P f [.exitLet] :=
  sl.sub (before := compileExpr value ++ [.enterLet] ++ compileExpr body)
    (inner := [.exitLet]) (after := []) (by simp [compileExpr, List.append_assoc])

private theorem iteCond_start {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {c yes no : Expr F}
    (sl : Slice P f (compileExpr (.ite c yes no))) :
    (iteCondSlice sl).startPC = sl.startPC := by
  apply pc_ext
  simp [iteCondSlice, Slice.sub]

private theorem iteCond_branch {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {c yes no : Expr F}
    (sl : Slice P f (compileExpr (.ite c yes no))) :
    (iteCondSlice sl).exitPC = (iteBranchSlice sl).startPC := by
  apply pc_ext
  simp [iteCondSlice, iteBranchSlice, Slice.sub]

private theorem iteBranch_yes {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {c yes no : Expr F}
    (sl : Slice P f (compileExpr (.ite c yes no))) :
    (iteBranchSlice sl).exitPC = (iteYesSlice sl).startPC := by
  apply pc_ext
  simp [iteBranchSlice, iteYesSlice, Slice.sub]

private theorem iteYes_jump {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {c yes no : Expr F}
    (sl : Slice P f (compileExpr (.ite c yes no))) :
    (iteYesSlice sl).exitPC = (iteJumpSlice sl).startPC := by
  apply pc_ext
  simp [iteYesSlice, iteJumpSlice, Slice.sub]

private theorem iteNo_exit {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {c yes no : Expr F}
    (sl : Slice P f (compileExpr (.ite c yes no))) :
    (iteNoSlice sl).exitPC = sl.exitPC := by
  apply pc_ext
  simp [iteNoSlice, Slice.sub, compileExpr]

private theorem iteBranch_false_advance {F : Type} [Fintype F] [DecidableEq F]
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

private theorem iteJump_exit_advance {F : Type} [Fintype F] [DecidableEq F]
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

private theorem letValue_start {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {value body : Expr F}
    (sl : Slice P f (compileExpr (.letE value body))) :
    (letValueSlice sl).startPC = sl.startPC := by
  apply pc_ext
  simp [letValueSlice, Slice.sub]

private theorem letValue_enter {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {value body : Expr F}
    (sl : Slice P f (compileExpr (.letE value body))) :
    (letValueSlice sl).exitPC = (letEnterSlice sl).startPC := by
  apply pc_ext
  simp [letValueSlice, letEnterSlice, Slice.sub]

private theorem letEnter_body {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {value body : Expr F}
    (sl : Slice P f (compileExpr (.letE value body))) :
    (letEnterSlice sl).exitPC = (letBodySlice sl).startPC := by
  apply pc_ext
  simp [letEnterSlice, letBodySlice, Slice.sub]

private theorem letBody_exit {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {value body : Expr F}
    (sl : Slice P f (compileExpr (.letE value body))) :
    (letBodySlice sl).exitPC = (letExitSlice sl).startPC := by
  apply pc_ext
  simp [letBodySlice, letExitSlice, Slice.sub]

private theorem letExit_outer {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {value body : Expr F}
    (sl : Slice P f (compileExpr (.letE value body))) :
    (letExitSlice sl).exitPC = sl.exitPC := by
  apply pc_ext
  simp [letExitSlice, Slice.sub, compileExpr]

theorem simulate_ite_true {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {env base : List V} {frames : List (Frame P)}
    {c yes no : Expr F} {v : V}
    (sl : Slice P f (compileExpr (.ite c yes no)))
    (hc : ∃ n, Steps n
      { pc := some (iteCondSlice sl).startPC,
        values := base, env := env, frames := frames }
      { pc := some (iteCondSlice sl).exitPC,
        values := .nat 1 :: base, env := env, frames := frames })
    (hy : ∃ n, Steps n
      { pc := some (iteYesSlice sl).startPC,
        values := base, env := env, frames := frames }
      { pc := some (iteYesSlice sl).exitPC,
        values := v :: base, env := env, frames := frames }) :
    ∃ n, Steps n
      { pc := some sl.startPC, values := base, env := env, frames := frames }
      { pc := some sl.exitPC, values := v :: base, env := env, frames := frames } := by
  obtain ⟨nc, hc⟩ := hc
  obtain ⟨ny, hy⟩ := hy
  rw [iteCond_start sl] at hc
  have hfetchBranch : fetch P (iteBranchSlice sl).startPC =
      .branch ((compileExpr yes).length + 2) := by
    simpa using (iteBranchSlice sl).fetch_start
  have hadvanceBranch : advance (iteBranchSlice sl).startPC 1 =
      some (iteBranchSlice sl).exitPC := by
    simpa using (iteBranchSlice sl).advance_start_length
  have hbranch : Steps 1
      { pc := some (iteBranchSlice sl).startPC,
        values := .nat 1 :: base, env := env, frames := frames }
      { pc := some (iteBranchSlice sl).exitPC,
        values := base, env := env, frames := frames } := by
    apply Steps.one
    simp [step, hfetchBranch, hadvanceBranch]
  rw [← iteCond_branch sl] at hbranch
  rw [← iteBranch_yes sl] at hy
  have hfetchJump : fetch P (iteJumpSlice sl).startPC =
      .jump ((compileExpr no).length + 1) := by
    simpa using (iteJumpSlice sl).fetch_start
  have hjump : Steps 1
      { pc := some (iteJumpSlice sl).startPC,
        values := v :: base, env := env, frames := frames }
      { pc := some sl.exitPC,
        values := v :: base, env := env, frames := frames } := by
    apply Steps.one
    simp [step, hfetchJump, iteJump_exit_advance sl]
  rw [← iteYes_jump sl] at hjump
  exact ⟨_, Steps.trans (Steps.trans (Steps.trans hc hbranch) hy) hjump⟩

theorem simulate_ite_false {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {env base : List V} {frames : List (Frame P)}
    {c yes no : Expr F} {v : V}
    (sl : Slice P f (compileExpr (.ite c yes no)))
    (hc : ∃ n, Steps n
      { pc := some (iteCondSlice sl).startPC,
        values := base, env := env, frames := frames }
      { pc := some (iteCondSlice sl).exitPC,
        values := .nat 0 :: base, env := env, frames := frames })
    (hn : ∃ n, Steps n
      { pc := some (iteNoSlice sl).startPC,
        values := base, env := env, frames := frames }
      { pc := some (iteNoSlice sl).exitPC,
        values := v :: base, env := env, frames := frames }) :
    ∃ n, Steps n
      { pc := some sl.startPC, values := base, env := env, frames := frames }
      { pc := some sl.exitPC, values := v :: base, env := env, frames := frames } := by
  obtain ⟨nc, hc⟩ := hc
  obtain ⟨nn, hn⟩ := hn
  rw [iteCond_start sl] at hc
  have hfetchBranch : fetch P (iteBranchSlice sl).startPC =
      .branch ((compileExpr yes).length + 2) := by
    simpa using (iteBranchSlice sl).fetch_start
  have hbranch : Steps 1
      { pc := some (iteBranchSlice sl).startPC,
        values := .nat 0 :: base, env := env, frames := frames }
      { pc := some (iteNoSlice sl).startPC,
        values := base, env := env, frames := frames } := by
    apply Steps.one
    simp [step, hfetchBranch, iteBranch_false_advance sl]
  rw [← iteCond_branch sl] at hbranch
  rw [iteNo_exit sl] at hn
  exact ⟨_, Steps.trans (Steps.trans hc hbranch) hn⟩

theorem simulate_let {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {f : F} {env base : List V} {frames : List (Frame P)}
    {value body : Expr F} {a v : V}
    (sl : Slice P f (compileExpr (.letE value body)))
    (ha : ∃ n, Steps n
      { pc := some (letValueSlice sl).startPC,
        values := base, env := env, frames := frames }
      { pc := some (letValueSlice sl).exitPC,
        values := a :: base, env := env, frames := frames })
    (hb : ∃ n, Steps n
      { pc := some (letBodySlice sl).startPC,
        values := base, env := a :: env, frames := .letE env :: frames }
      { pc := some (letBodySlice sl).exitPC,
        values := v :: base, env := a :: env, frames := .letE env :: frames }) :
    ∃ n, Steps n
      { pc := some sl.startPC, values := base, env := env, frames := frames }
      { pc := some sl.exitPC, values := v :: base, env := env, frames := frames } := by
  obtain ⟨na, ha⟩ := ha
  obtain ⟨nb, hb⟩ := hb
  rw [letValue_start sl] at ha
  have hfetchEnter : fetch P (letEnterSlice sl).startPC = .enterLet := by
    simpa using (letEnterSlice sl).fetch_start
  have hadvanceEnter : advance (letEnterSlice sl).startPC 1 =
      some (letEnterSlice sl).exitPC := by
    simpa using (letEnterSlice sl).advance_start_length
  have henter : Steps 1
      { pc := some (letEnterSlice sl).startPC,
        values := a :: base, env := env, frames := frames }
      { pc := some (letEnterSlice sl).exitPC,
        values := base, env := a :: env, frames := .letE env :: frames } := by
    apply Steps.one
    simp [step, hfetchEnter, hadvanceEnter]
  rw [← letValue_enter sl] at henter
  rw [← letEnter_body sl] at hb
  have hfetchExit : fetch P (letExitSlice sl).startPC = .exitLet := by
    simpa using (letExitSlice sl).fetch_start
  have hadvanceExit : advance (letExitSlice sl).startPC 1 =
      some (letExitSlice sl).exitPC := by
    simpa using (letExitSlice sl).advance_start_length
  have hexit : Steps 1
      { pc := some (letExitSlice sl).startPC,
        values := v :: base, env := a :: env, frames := .letE env :: frames }
      { pc := some (letExitSlice sl).exitPC,
        values := v :: base, env := env, frames := frames } := by
    apply Steps.one
    simp [step, hfetchExit, hadvanceExit]
  rw [← letBody_exit sl] at hexit
  rw [letExit_outer sl] at hexit
  exact ⟨_, Steps.trans (Steps.trans (Steps.trans ha henter) hb) hexit⟩

end RegisterAutomata.PSpace.Lang.Runtime
