import RegisterAutomata.Reduction.PrefixProtocol

namespace RegisterAutomata.Prefix

attribute [local instance] Dense.valueLT

def AnchorDomain {s c : Nat} (spec : CoreSpec s c) (anchors : Fin s → Rat) (x : Rat) : Prop :=
  x < anchors ⟨0, spec.positive⟩ ∨
    anchors ⟨s - 1, by have := spec.positive; omega⟩ < x ∨ ∃ i, x = anchors i

def simulationState {s q k : Nat} (anchors : Fin s → Rat) (st : Configuration Rat q k) :
    Configuration Dense.Value (s + q) (s + k) :=
  (⟨s + st.1.val, by have := st.1.isLt; omega⟩,
    joinRegisters (fun i => some (anchors i)) (fun i => some (st.2 i)))

def simulationLetter {a : Nat} (x : Letter Rat a) : Letter Dense.Value (a + 1) :=
  (x.1.castSucc, some x.2)

theorem some_guard_eval_iff {k c : Nat} (g : Guard k c) (cs : Fin c → Rat)
    (input : Rat) (old new : Fin k → Rat) :
    g.eval (fun i => some (cs i)) (some input) (fun i => some (old i))
      (fun i => some (new i)) ↔ g.eval cs input old new := by
  exact g.eval_map_iff some (Option.some_injective Rat) (fun _ _ => Iff.rfl) cs input old new

theorem some_lt_some (x y : Rat) : (some x : Dense.Value) < some y ↔ x < y := Iff.rfl

theorem simulation_step_iff {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) (anchors : Fin s → Rat)
    (old new : Configuration Rat q k) (x : Letter Rat a) :
    Step (compile spec A) Dense.noConstants (simulationState anchors old)
      (simulationLetter x) (simulationState anchors new) ↔
      AnchorDomain spec anchors x.2 ∧ (∀ i, AnchorDomain spec anchors (new.2 i)) ∧
        Step A (anchors ∘ spec.constantAnchor) old x new := by
  have hp : ¬s + old.1.val < s := by omega
  have ht : s ≤ s + new.1.val := by omega
  simp only [Step, compile, simulationState, simulationLetter, hp, dite_false,
    Fin.val_castSucc, x.1.isLt, dite_true, ht, Nat.add_sub_cancel_left]
  simp only [Guard.eval, freezeAnchors, allGuards_eval_iff,
    Term.eval, joinRegisters_anchor, domainGuard_eval_iff, joinRegisters_work,
    translateGuard_eval_iff, AnchorDomain, Dense.noConstants,
    Option.some.injEq, some_lt_some, Function.comp_def]
  rw [some_guard_eval_iff]
  simp

theorem simulation_step_decode {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) (anchors : Fin s → Rat)
    (old : Configuration Rat q k) (x : Letter Rat a)
    (target : Configuration Dense.Value (s + q) (s + k))
    (hstep : Step (compile spec A) Dense.noConstants (simulationState anchors old)
      (simulationLetter x) target) :
    ∃ new : Configuration Rat q k, target = simulationState anchors new ∧
      AnchorDomain spec anchors x.2 ∧ (∀ i, AnchorDomain spec anchors (new.2 i)) ∧
      Step A (anchors ∘ spec.constantAnchor) old x new := by
  classical
  have hp : ¬s + old.1.val < s := by omega
  have ht : s ≤ target.1.val := by
    by_contra h
    simpa [Step, compile, simulationState, simulationLetter, hp, x.1.isLt, h,
      falseGuard, Guard.eval] using hstep
  have hg : (Guard.conj freezeAnchors
      (.conj (domainGuard spec .input)
        (.conj (allGuards (fun i : Fin k => domainGuard spec (.new (workIndex i))))
          (translateGuard spec (A.guard old.1 x.1 ⟨target.1.val - s, by have := target.1.isLt; omega⟩))))).eval
      Dense.noConstants (some x.2)
      (joinRegisters (fun i => some (anchors i)) (fun i => some (old.2 i))) target.2 := by
    simpa [Step, compile, simulationState, simulationLetter, hp, x.1.isLt, ht] using hstep
  have ha : ∀ i : Fin s, target.2 (anchorIndex i) = some (anchors i) := by
    simpa [freezeAnchors, allGuards_eval_iff, Guard.eval, Term.eval] using hg.1
  have hw : ∀ i : Fin k, ∃ v : Rat, target.2 (workIndex i) = some v := by
    intro i
    have hi := (allGuards_eval_iff ..).mp hg.2.2.1 i
    cases he : target.2 (workIndex i) with
    | none =>
      exact False.elim ((domainGuard_rejects_bottom spec (some x.2)
        (joinRegisters (fun j => some (anchors j)) (fun j => some (old.2 j))) target.2
        (fun j => ⟨anchors j, joinRegisters_anchor ..⟩) (.new (workIndex i)) he) hi)
    | some v => exact ⟨v, rfl⟩
  choose values hvalues using hw
  let new : Configuration Rat q k := (⟨target.1.val - s, by have := target.1.isLt; omega⟩, values)
  have heq : target = simulationState anchors new := by
    apply Prod.ext
    · apply Fin.ext
      simp only [simulationState, new]
      omega
    · funext r
      induction r using Fin.addCases with
      | left i =>
        change target.2 (anchorIndex i) = (simulationState anchors new).2 (anchorIndex i)
        simpa [simulationState] using ha i
      | right i =>
        change target.2 (workIndex i) = (simulationState anchors new).2 (workIndex i)
        simpa [simulationState, new] using hvalues i
  refine ⟨new, heq, ?_⟩
  rw [heq] at hstep
  exact (simulation_step_iff spec A anchors old new x).mp hstep

theorem simulation_run_map {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) (anchors : Fin s → Rat)
    {old last : Configuration Rat q k} {word : List (Letter Rat a)}
    {trace : List (Configuration Rat q k)}
    (hr : Run A (anchors ∘ spec.constantAnchor) old word trace last)
    (hword : ∀ x ∈ word, AnchorDomain spec anchors x.2)
    (htrace : ∀ st ∈ trace, ∀ i, AnchorDomain spec anchors (st.2 i)) :
    Run (compile spec A) Dense.noConstants (simulationState anchors old)
      (word.map simulationLetter) (trace.map (simulationState anchors))
      (simulationState anchors last) := by
  induction hr with
  | nil st => exact .nil _
  | @cons st next last x word trace hs htail ih =>
    apply Run.cons ((simulation_step_iff spec A anchors st next x).mpr
      ⟨hword x (by simp), htrace next (by simp), hs⟩)
    exact ih (fun y hy => hword y (by simp [hy])) (fun y hy => htrace y (by simp [hy]))

theorem simulation_run_decode {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) (anchors : Fin s → Rat)
    (old : Configuration Rat q k) (word : List (Letter Rat a))
    (trace : List (Configuration Dense.Value (s + q) (s + k)))
    (last : Configuration Dense.Value (s + q) (s + k))
    (hr : Run (compile spec A) Dense.noConstants (simulationState anchors old)
      (word.map simulationLetter) trace last) :
    ∃ originalTrace originalLast,
      trace = originalTrace.map (simulationState anchors) ∧
      last = simulationState anchors originalLast ∧
      Run A (anchors ∘ spec.constantAnchor) old word originalTrace originalLast ∧
      (∀ x ∈ word, AnchorDomain spec anchors x.2) ∧
      (∀ st ∈ originalTrace, ∀ i, AnchorDomain spec anchors (st.2 i)) := by
  induction word generalizing old trace last with
  | nil =>
    cases hr
    exact ⟨[], old, rfl, rfl, .nil _, by simp, by simp⟩
  | cons x word ih =>
    cases hr with
    | cons hs htail =>
      obtain ⟨next, heq, hx, hnext, hstep⟩ := simulation_step_decode spec A anchors old x _ hs
      subst heq
      obtain ⟨originalTrace, originalLast, ht, hl, hrun, hw, hv⟩ := ih next _ _ htail
      refine ⟨next :: originalTrace, originalLast, ?_, hl, .cons hstep hrun, ?_, ?_⟩
      · simp [ht]
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact hw y hy
      · intro st hst
        rcases List.mem_cons.mp hst with rfl | hst
        · exact hnext
        · exact hv st hst

theorem simulationState_injective {s q k : Nat} (anchors : Fin s → Rat) :
    Function.Injective (simulationState (q := q) (k := k) anchors) := by
  intro x y h
  apply Prod.ext
  · have hc := congrArg (fun z => z.1.val) h
    apply Fin.ext
    simpa [simulationState] using hc
  · funext i
    have hv := congrArg (fun z => z.2 (workIndex i)) h
    simpa [simulationState] using hv

theorem simulation_final {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) (anchors : Fin s → Rat) (st : Configuration Rat q k) :
    (compile spec A).final (simulationState anchors st).1 = A.final st.1 := by
  have h : ¬s + st.1.val < s := by omega
  simp [compile, simulationState, h]

end RegisterAutomata.Prefix
