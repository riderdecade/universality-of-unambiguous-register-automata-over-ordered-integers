import RegisterAutomata.PSpace.Machine.Snippet

namespace RegisterAutomata.PSpace.Machine

open Turing

/-- Replacing one stack by an arbitrary list preserves the expected balance of
the total number of stack cells. -/
theorem total_update_balance {L : Layout} (s : Stacks L) (key : L.K)
    (xs : List (L.Γ key)) :
    total L (Function.update s key xs) + (s key).length =
      total L s + xs.length := by
  classical
  let lengths : L.K → Nat := fun q => (s q).length
  have hfun : (fun q => ((Function.update s key xs) q).length) =
      Function.update lengths key xs.length := by
    funext q
    by_cases hq : q = key
    · subst q
      simp [lengths]
    · simp [hq, lengths]
  simp only [total, hfun]
  rw [Finset.sum_update_of_mem (Finset.mem_univ key)]
  rw [← Finset.sum_erase_add Finset.univ lengths (Finset.mem_univ key)]
  simp only [Finset.sdiff_singleton_eq_erase, lengths]
  omega

@[simp] theorem total_update_cons {L : Layout} (s : Stacks L) (key : L.K)
    (a : L.Γ key) :
    total L (Function.update s key (a :: s key)) = total L s + 1 := by
  have h := total_update_balance s key (a :: s key)
  simp only [List.length_cons] at h
  omega

theorem total_update_tail_le {L : Layout} (s : Stacks L) (key : L.K) :
    total L (Function.update s key (s key).tail) ≤ total L s := by
  have h := total_update_balance s key (s key).tail
  have htail : (s key).tail.length ≤ (s key).length := by
    cases s key <;> simp
  omega

end RegisterAutomata.PSpace.Machine

namespace Turing.TM2.Stmt

open RegisterAutomata.PSpace.Machine

/-- Maximum number of pushes along any single `stepAux` control path. -/
def maxPushes {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → Nat
  | .push _ _ next => 1 + maxPushes next
  | .peek _ _ next => maxPushes next
  | .pop _ _ next => maxPushes next
  | .load _ next => maxPushes next
  | .branch _ yes no => max (maxPushes yes) (maxPushes no)
  | .goto _ | .halt => 0

/-- One execution of a structured statement can allocate no more stack cells
than the number of pushes on its selected path. -/
theorem stepAux_total_le {L : Layout} {Λ σ : Type}
    (stmt : TM2.Stmt L.Γ Λ σ) (var : σ) (s : Stacks L) :
    total L (TM2.stepAux stmt var s).stk ≤ total L s + stmt.maxPushes := by
  induction stmt generalizing var s with
  | push key value next ih =>
      simp only [TM2.stepAux, maxPushes]
      have hnext := ih var (Function.update s key (value var :: s key))
      rw [total_update_cons] at hnext
      omega
  | peek key update next ih =>
      simpa only [TM2.stepAux, maxPushes] using ih (update var (s key).head?) s
  | pop key update next ih =>
      simp only [TM2.stepAux, maxPushes]
      have hnext := ih (update var (s key).head?)
        (Function.update s key (s key).tail)
      exact hnext.trans (Nat.add_le_add_right (total_update_tail_le s key) _)
  | load update next ih =>
      simpa only [TM2.stepAux, maxPushes] using ih (update var) s
  | branch test yes no ihYes ihNo =>
      simp only [TM2.stepAux, maxPushes]
      by_cases h : test var
      · simpa [h] using (ihYes var s).trans
          (Nat.add_le_add_left (Nat.le_max_left _ _) _)
      · simpa [h] using (ihNo var s).trans
          (Nat.add_le_add_left (Nat.le_max_right _ _) _)
  | goto target => simp [TM2.stepAux, maxPushes]
  | halt => simp [TM2.stepAux, maxPushes]

end Turing.TM2.Stmt

namespace RegisterAutomata.PSpace.Machine

open Turing

/-- A uniform one-step allocation bound for every label of a finite program. -/
def Prog.pushBound {L : Layout} (P : Prog L) : Nat :=
  Finset.univ.sup (fun label : P.Label => (P.code label).maxPushes)

/-- Every label-specific statement bound is below the program-wide bound. -/
theorem code_maxPushes_le_pushBound {L : Layout} (P : Prog L)
    (label : P.Label) :
    (P.code label).maxPushes ≤ P.pushBound := by
  exact Finset.le_sup (s := Finset.univ)
    (f := fun current : P.Label => (P.code current).maxPushes)
    (Finset.mem_univ label)

/-- The statement bound specialized to the code stored at one program label. -/
theorem prog_stepAux_total_le {L : Layout} (P : Prog L) (label : P.Label)
    (var : P.Var) (s : Stacks L) :
    total L (TM2.stepAux (P.code label) var s).stk ≤
      total L s + (P.code label).maxPushes :=
  TM2.Stmt.stepAux_total_le (P.code label) var s

/-- A compiled program step at a known label satisfies the corresponding code
label's structural push bound. -/
theorem prog_step_total_le {L : Layout} (P : Prog L) (label : P.Label)
    (var : P.Var) (s : Stacks L) (out : (compile P).Cfg)
    (step : (compile P).step ⟨some label, var, s⟩ = some out) :
    total L out.stk ≤ total L s + (P.code label).maxPushes := by
  simp only [compile_step, TM2.step] at step
  have hout := Option.some.inj step
  subst out
  exact prog_stepAux_total_le P label var s

/-- Any successful compiled step grows the total stack size by at most the
program-wide push bound. -/
theorem compiled_step_total_le_pushBound {L : Layout} (P : Prog L)
    (cfg out : (compile P).Cfg)
    (step : (compile P).step cfg = some out) :
    total L out.stk ≤ total L cfg.stk + P.pushBound := by
  rcases cfg with ⟨label, var, stk⟩
  cases label with
  | none => simp [Turing.TM2.step] at step
  | some label =>
      have hstep := prog_step_total_le P label var stk out step
      exact hstep.trans (Nat.add_le_add_left
        (code_maxPushes_le_pushBound P label) _)

/-- A successful run from an arbitrary live configuration satisfies the
linear accumulated allocation bound. -/
theorem cfgRun_total_le {L : Layout} (P : Prog L)
    (initial : (compile P).Cfg) (time : Nat) (out : (compile P).Cfg)
    (run : cfgRun P initial time = some out) :
    total L out.stk ≤ total L initial.stk + time * P.pushBound := by
  induction time generalizing out with
  | zero =>
      have hout : initial = out := Option.some.inj run
      subst out
      simp
  | succ time ih =>
      rw [cfgRun_succ] at run
      cases hprefix : cfgRun P initial time with
      | none => simp [hprefix] at run
      | some before =>
          have hstep : (compile P).step before = some out := by
            simpa [hprefix] using run
          have hbefore := ih before hprefix
          have hafter := compiled_step_total_le_pushBound P before out hstep
          simp only [Nat.add_mul]
          omega

/-- The canonical machine run satisfies the same accumulated allocation
bound. -/
theorem machineRun_total_le {L : Layout} (P : Prog L) (initial : Stacks L)
    (time : Nat) (out : (compile P).Cfg)
    (run : machineRun P initial time = some out) :
    total L out.stk ≤ total L initial + time * P.pushBound := by
  have h := cfgRun_total_le P (startCfg P initial) time out run
  simpa [startCfg] using h

/-- An exact run to the canonical halted configuration automatically yields
an `Exec` certificate with the program-wide linear space bound. -/
theorem exec_of_exact_run_pushBound {L : Layout} (P : Prog L)
    (initial final : Stacks L) (time : Nat)
    (run : machineRun P initial time = some (haltCfg P final)) :
    Exec P initial final time
      (total L initial + time * P.pushBound) := by
  constructor
  · exact run
  · intro elapsed cfg live
    have helapsed : elapsed ≤ time := by
      by_contra hnot
      have hlate : time + 1 ≤ elapsed := by omega
      have haltedNext : machineRun P initial (time + 1) = none := by
        rw [machineRun_succ, run]
        rfl
      have noneLater := machineRun_none_of_le P initial haltedNext hlate
      rw [live] at noneLater
      contradiction
    have htotal := machineRun_total_le P initial elapsed cfg live
    exact htotal.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right P.pushBound helapsed) _)

end RegisterAutomata.PSpace.Machine
