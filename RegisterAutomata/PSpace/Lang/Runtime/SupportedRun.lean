import RegisterAutomata.PSpace.Lang.Runtime.SupportedTime

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

/-- A run of the abstract VM in which every step is realized by a finite macro
and every state on the trace (both endpoints included) has logical size at most
`cap`.  The index is the total macro time. -/
inductive SupportedRun {F : Type} [Fintype F] [DecidableEq F] (P : Program F)
    (cap : Nat) : Nat → State P → State P → Prop
  | zero {s : State P} (size : s.logicalSize ≤ cap) : SupportedRun P cap 0 s s
  | step {time rest : Nat} {s next out : State P}
      (size : s.logicalSize ≤ cap)
      (h : FiniteSupportedStep P s next time)
      (tail : SupportedRun P cap rest next out) :
      SupportedRun P cap (time + rest) s out

namespace SupportedRun

variable {F : Type} [Fintype F] [DecidableEq F] {P : Program F} {cap : Nat}

theorem start_size {t : Nat} {a b : State P} (h : SupportedRun P cap t a b) :
    a.logicalSize ≤ cap := by
  cases h with
  | zero size => exact size
  | step size _ _ => exact size

theorem exists_steps {t : Nat} {a b : State P} (h : SupportedRun P cap t a b) :
    ∃ n, Steps n a b := by
  induction h with
  | zero _ => exact ⟨0, Steps.zero _⟩
  | step _ hs _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, Steps.succ hs.vm_step hn⟩

end SupportedRun

theorem FiniteSupportedStep.pc_some {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {s n : State P} {t : Nat}
    (h : FiniteSupportedStep P s n t) : ∃ pc, s.pc = some pc := by
  cases h <;> exact ⟨_, rfl⟩

/-- A live canonical boundary is determined by its state. -/
theorem CanonicalBoundary.live_unique {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {s : State P} {pc : PC P} {c1 c2 : (compile (coreSubsetDispatcher P)).Cfg}
    (hpc : s.pc = some pc)
    (h1 : CanonicalBoundary P [] [] s c1) (h2 : CanonicalBoundary P [] [] s c2) :
    c1 = c2 := by
  cases h1 with
  | live pc1 v1 e1 f1 =>
      cases h2 with
      | live pc2 v2 e2 f2 => rfl
  | topHalt r v e => simp at hpc

theorem CanonicalBoundary.total_le {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {s : State P} {c : (compile (coreSubsetDispatcher P)).Cfg}
    (h : CanonicalBoundary P [] [] s c) :
    total (vmLayout P) c.stk ≤ 6 * s.logicalSize := by
  cases h with
  | live pc v e f =>
      have := vmBoundaryStacks_total_le_logicalSize P [] []
        ({ pc := some pc, values := v, env := e, frames := f } : State P)
      simpa [coreSubsetCfg] using this
  | topHalt r v e =>
      have := vmBoundaryStacks_total_le_logicalSize P [] []
        ({ pc := none, values := v, env := e, frames := [] } : State P)
      simpa [coreSubsetTopRetCfg] using this

theorem MacroRunWithin.weaken {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {a b : (compile (coreSubsetDispatcher P)).Cfg}
    {t p q : Nat} (h : MacroRunWithin P a b t p) (hpq : p ≤ q) :
    MacroRunWithin P a b t q :=
  ⟨h.1, fun e he c hc => (h.2 e he c hc).trans hpq⟩

/-- A supported run lifts to one exact dispatcher run whose peak is linear in
`cap` (the time of each macro is itself linear in `cap`). -/
theorem SupportedRun.lift {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {cap t : Nat} {a b : State P}
    (h : SupportedRun P cap t a b) :
    ∀ ca, CanonicalBoundary P [] [] a ca →
      ∃ cb, CanonicalBoundary P [] [] b cb ∧
        MacroRunWithin P ca cb t
          (6 * cap + 2000 * cap * (coreSubsetDispatcher P).pushBound) := by
  induction h with
  | zero size =>
      intro ca hca
      refine ⟨ca, hca, ?_, ?_⟩
      · rfl
      · intro e he c hc
        have he0 : e = 0 := by omega
        subst he0
        have hc' : c = ca := by simpa [cfgRun] using hc.symm
        subst hc'
        have := hca.total_le
        omega
  | @step time rest s next out size hs tl ih =>
      intro ca hca
      obtain ⟨pc, hpc⟩ := hs.pc_some
      obtain ⟨i, f, hi, hf, hm⟩ := hs.refines
      have hi' : i = ca := hi.live_unique hpc hca
      subst hi'
      obtain ⟨cb, hcb, hm2⟩ := ih f hf
      have hnext := tl.start_size
      have htime := hs.time_le
      have hbound : total (vmLayout P) i.stk +
          time * (coreSubsetDispatcher P).pushBound ≤
          6 * cap + 2000 * cap * (coreSubsetDispatcher P).pushBound := by
        have h1 := hi.total_le
        have h2 : time ≤ 2000 * cap := by omega
        have h3 : time * (coreSubsetDispatcher P).pushBound ≤
            2000 * cap * (coreSubsetDispatcher P).pushBound :=
          Nat.mul_le_mul_right _ h2
        omega
      refine ⟨cb, hcb, ?_⟩
      have := (hm.weaken hbound).trans hm2
      simpa using this

end RegisterAutomata.PSpace.Lang.Runtime
