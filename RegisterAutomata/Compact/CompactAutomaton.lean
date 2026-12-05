import RegisterAutomata.Compact.CompactPayload
import RegisterAutomata.Reduction.PrefixCompiler
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

namespace RegisterAutomata.Compact
attribute [local instance] Dense.valueLT

abbrev SimData (q k s : Nat) := Fin q × (Fin k → Tag s)
abbrev InputData (a s : Nat) := Fin a × Tag s
abbrev simCount (q k s : Nat) := Fintype.card (Fin q × (Fin k → Fin (s+2)))
abbrev inputCount (a s : Nat) := Fintype.card (Fin a × Fin (s+2))

noncomputable def simCodec (q k s : Nat) := Fintype.equivFin (Fin q × (Fin k → Fin (s+2)))
noncomputable def inputCodec (a s : Nat) := Fintype.equivFin (Fin a × Fin (s+2))

noncomputable def simState {q k s : Nat} (d : SimData q k s) : Fin (simCount q k s+1) :=
  (simCodec q k s (d.1, fun i => tagNumber (d.2 i))).succ

noncomputable def stateData {q k s : Nat} : Fin (simCount q k s+1) → Option (SimData q k s) :=
  Fin.cases none (fun j => let d := (simCodec q k s).symm j
    some (d.1, fun i => tagOfNumber (d.2 i)))

noncomputable def taggedLetter {a s : Nat} (d : InputData a s) : Fin (inputCount a s+1) :=
  (inputCodec a s (d.1, tagNumber d.2)).succ

noncomputable def letterData {a s : Nat} : Fin (inputCount a s+1) → Option (InputData a s) :=
  Fin.cases none (fun j => let d := (inputCodec a s).symm j
    some (d.1, tagOfNumber d.2))

@[simp] theorem tag_decode_encode {s : Nat} (t : Tag s) : tagOfNumber (tagNumber t) = t :=
  (tagEquiv s).left_inv t

@[simp] theorem stateData_zero {q k s : Nat} : @stateData q k s 0 = none := rfl
@[simp] theorem letterData_zero {a s : Nat} : @letterData a s 0 = none := rfl

@[simp] theorem stateData_simState {q k s : Nat} (d : SimData q k s) :
    stateData (simState d) = some d := by
  simp [stateData, simState]

@[simp] theorem letterData_taggedLetter {a s : Nat} (d : InputData a s) :
    letterData (taggedLetter d) = some d := by
  simp [letterData, taggedLetter]

def singlePrefixGuard (k : Nat) : Guard (k+1) 0 :=
  allConditions (fun i : Fin (k+1) => .equal (.new i) .input)

theorem singlePrefixGuard_eval {k : Nat} (input : Rat)
    (old new : Fin (k+1) → Dense.Value) :
    (singlePrefixGuard k).eval Dense.noConstants (some input) old new ↔
      new = fun _ => some input := by
  simp [singlePrefixGuard, allConditions_eval, Guard.eval, Term.eval, funext_iff]

/-- Actual finite constant-free dense automaton. State/letter 0 is the one
prefix marker; all remaining states and letters encode finite tag data. -/
noncomputable def compactCompile {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) :
    Automaton (inputCount a s+1) (simCount q k s+1) (k+1) 0 := by
  classical
  exact {
    initial := 0
    final := fun p => match stateData p with
      | none => false
      | some d => A.final d.1
    guard := fun p x t => match stateData p, letterData x, stateData t with
      | none, none, some d =>
          if d = (A.initial, fun _ => .core spec.zeroAnchor) then singlePrefixGuard k else .neg .truth
      | some old, some input, some new =>
          simulationGuard spec.constantAnchor input.2 old.2 new.2 (A.guard old.1 input.1 new.1)
      | _, _, _ => .neg .truth }

theorem prefix_step {a q k c s : Nat} (spec : Prefix.CoreSpec s c) (A : Automaton a q k c)
    (input : Rat) (old new : Fin (k+1) → Dense.Value) :
    Step (compactCompile spec A) Dense.noConstants (0, old) (0, some input)
      (simState (A.initial, fun _ => .core spec.zeroAnchor), new) ↔
      new = fun _ => some input := by
  simp [Step, compactCompile, singlePrefixGuard_eval]

theorem simulation_step_iff {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (l : Int) (os ns : SimData q k s) (idata : InputData a s)
    (input : Rat) (old new : Fin (k+1) → Dense.Value) :
    Step (compactCompile spec A) Dense.noConstants (simState os, old) (taggedLetter idata, some input)
      (simState ns, new) ↔
    ∃ anchor : Rat, ∃ p r : Fin k → Rat,
      old = packSome anchor p ∧ new = packSome anchor r ∧
      Canonical anchor idata.2 input ∧ (∀ i, Canonical anchor (os.2 i) (p i)) ∧
      (∀ i, Canonical anchor (ns.2 i) (r i)) ∧
      Step A (fun j => (l : Rat)+(spec.constantAnchor j).val)
        (os.1, fun i => realValue l anchor (os.2 i) (p i))
        (idata.1, realValue l anchor idata.2 input)
        (ns.1, fun i => realValue l anchor (ns.2 i) (r i)) := by
  simpa only [Step, compactCompile, stateData_simState, letterData_taggedLetter] using
    simulationGuard_iff spec.positive l spec.constantAnchor idata.2 os.2 ns.2
      (A.guard os.1 idata.1 ns.1) input old new

theorem step_cases {a q k c s : Nat} (spec : Prefix.CoreSpec s c) (A : Automaton a q k c)
    (p t : Fin (simCount q k s+1)) (x : Fin (inputCount a s+1))
    (input : Rat) (old new : Fin (k+1) → Dense.Value)
    (h : Step (compactCompile spec A) Dense.noConstants (p, old) (x, some input) (t, new)) :
    (stateData p = none ∧ letterData x = none ∧
      stateData t = some (A.initial, fun _ => .core spec.zeroAnchor) ∧ new = fun _ => some input) ∨
    ∃ os : SimData q k s, ∃ idata : InputData a s, ∃ ns : SimData q k s,
      stateData p = some os ∧ letterData x = some idata ∧ stateData t = some ns ∧
      (simulationGuard spec.constantAnchor idata.2 os.2 ns.2 (A.guard os.1 idata.1 ns.1)).eval
        Dense.noConstants (some input) old new := by
  cases hp : stateData p with
  | none =>
      cases hx : letterData x with
      | some idata => simp [Step, compactCompile, hp, hx, Guard.eval] at h
      | none =>
          cases ht : stateData t with
          | none => simp [Step, compactCompile, hp, hx, ht, Guard.eval] at h
          | some ns =>
              by_cases hn : ns = (A.initial, fun _ => .core spec.zeroAnchor)
              · have hv : new = fun _ => some input := by
                  simpa [Step, compactCompile, hp, hx, ht, hn, singlePrefixGuard_eval] using h
                exact Or.inl ⟨rfl, rfl, congrArg some hn, hv⟩
              · simp [Step, compactCompile, hp, hx, ht, hn, Guard.eval] at h
  | some os =>
      cases hx : letterData x with
      | none => simp [Step, compactCompile, hp, hx, Guard.eval] at h
      | some idata =>
          cases ht : stateData t with
          | none => simp [Step, compactCompile, hp, hx, ht, Guard.eval] at h
          | some ns =>
              exact Or.inr ⟨os, idata, ns, rfl, rfl, rfl,
                by simpa only [Step, compactCompile, hp, hx, ht] using h⟩

def GoodConfiguration {q k s : Nat} (v : Configuration Dense.Value (simCount q k s+1) (k+1)) : Prop :=
  ∃ d : SimData q k s, ∃ anchor : Rat, ∃ p : Fin k → Rat,
    stateData v.1 = some d ∧ v.2 = packSome anchor p ∧ ∀ i, Canonical anchor (d.2 i) (p i)

/-- Every actual transition on a real input ends in a fully canonical
simulation configuration, even when its starting valuation is arbitrary. -/
theorem step_target_good {a q k c s : Nat} (spec : Prefix.CoreSpec s c) (A : Automaton a q k c)
    (u v : Configuration Dense.Value (simCount q k s+1) (k+1))
    (x : Letter Rat (inputCount a s+1))
    (h : Step (compactCompile spec A) Dense.noConstants u (mapLetter some x) v) :
    GoodConfiguration v := by
  rcases step_cases spec A u.1 v.1 x.1 x.2 u.2 v.2 h with hp | hs
  · obtain ⟨_, _, ht, hv⟩ := hp
    refine ⟨(A.initial, fun _ => .core spec.zeroAnchor), x.2, (fun _ => x.2), ht, ?_, ?_⟩
    · rw [hv]
      funext i
      refine Fin.cases rfl (fun j => rfl) i
    · intro i; rfl
  · obtain ⟨os, idata, ns, _, _, ht, hg⟩ := hs
    obtain ⟨anchor, p, r, _, hr, _, _, hc, _⟩ :=
      (simulationGuard_iff spec.positive 0 spec.constantAnchor idata.2 os.2 ns.2
        (A.guard os.1 idata.1 ns.1) x.2 u.2 v.2).mp hg
    exact ⟨ns, anchor, r, ht, hr, hc⟩

/-- No assumed invariant: constructor induction proves canonicality for
every trace produced by any run on real input words. -/
theorem run_targets_good {a q k c s : Nat} (spec : Prefix.CoreSpec s c) (A : Automaton a q k c)
    {u v : Configuration Dense.Value (simCount q k s+1) (k+1)}
    {word : List (Letter Rat (inputCount a s+1))}
    {trace : List (Configuration Dense.Value (simCount q k s+1) (k+1))}
    (h : Run (compactCompile spec A) Dense.noConstants u (Dense.inputWord word) trace v) :
    ∀ z ∈ trace, GoodConfiguration z := by
  induction word generalizing u v trace with
  | nil => cases h; simp
  | cons x word ih =>
      cases h with
      | cons hs hr =>
          have ht := step_target_good spec A _ _ x hs
          have hh := ih hr
          simpa only [List.mem_cons, forall_eq_or_imp] using And.intro ht hh

theorem accepting_targets_good {a q k c s : Nat} (spec : Prefix.CoreSpec s c) (A : Automaton a q k c)
    {word : List (Letter Rat (inputCount a s+1))}
    {trace : List (Configuration Dense.Value (simCount q k s+1) (k+1))}
    (h : Dense.AcceptingTrace (compactCompile spec A) word trace) :
    ∀ z ∈ trace, GoodConfiguration z := by
  obtain ⟨last, hr, _⟩ := h
  exact run_targets_good spec A hr

theorem no_empty_acceptance {a q k c s : Nat} (spec : Prefix.CoreSpec s c) (A : Automaton a q k c) :
    ¬Dense.Accepts (compactCompile spec A) [] := by
  rw [Dense.accepts_nil_iff]
  simp [compactCompile]

end RegisterAutomata.Compact
