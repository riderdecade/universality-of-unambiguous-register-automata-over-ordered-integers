import RegisterAutomata.Reduction.SuffixSimulation

namespace RegisterAutomata.Prefix

attribute [local instance] Dense.valueLT

theorem run_append {α : Type} [LT α] {a q k c : Nat}
    {A : Automaton a q k c} {cs : Fin c → α}
    {start middle last : Configuration α q k} {left right : List (Letter α a)}
    {lt rt : List (Configuration α q k)}
    (hl : Run A cs start left lt middle) (hr : Run A cs middle right rt last) :
    Run A cs start (left ++ right) (lt ++ rt) last := by
  induction hl with
  | nil => exact hr
  | cons hs _ ih => exact .cons hs (ih hr)

theorem run_splitAppend {α : Type} [LT α] {a q k c : Nat}
    {A : Automaton a q k c} {cs : Fin c → α}
    (left right : List (Letter α a)) (start last : Configuration α q k)
    (trace : List (Configuration α q k))
    (hr : Run A cs start (left ++ right) trace last) :
    ∃ middle lt rt, trace = lt ++ rt ∧ Run A cs start left lt middle ∧
      Run A cs middle right rt last := by
  induction left generalizing start trace with
  | nil => exact ⟨start, [], trace, rfl, .nil _, hr⟩
  | cons x left ih =>
    cases hr with
    | cons hs htail =>
      obtain ⟨middle, lt, rt, he, hl, hr⟩ := ih _ _ htail
      exact ⟨middle, _ :: lt, rt, by simp [he], .cons hs hl, hr⟩

def encodedWord {a c s : Nat} (spec : CoreSpec s c) (anchors : Fin s → Rat)
    (word : List (Letter Rat a)) : List (Letter Rat (a + 1)) :=
  prefixWord spec anchors ++ word.map (fun x => (x.1.castSucc, x.2))

def canonicalPrefixTrace {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) (anchors : Fin s → Rat) :=
  List.ofFn (fun i : Fin s => prefixState spec A anchors (i.val + 1))

theorem input_encodedWord {a c s : Nat} (spec : CoreSpec s c) (anchors : Fin s → Rat)
    (word : List (Letter Rat a)) :
    Dense.inputWord (encodedWord spec anchors word) =
      Dense.inputWord (prefixWord spec anchors) ++ word.map simulationLetter := by
  simp [Dense.inputWord, encodedWord, List.map_map, Function.comp_def, mapLetter,
    simulationLetter]

theorem prefix_end {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) (anchors : Fin s → Rat) :
    prefixState spec A anchors s =
      simulationState anchors (A.initial, fun _ => anchors spec.zeroAnchor) := by
  simp [prefixState, prefixControl, prefixRegisters_complete, simulationState]

theorem encoded_acceptingTrace_iff {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) (anchors : Fin s → Rat) (hinc : StrictMono anchors)
    (word : List (Letter Rat a))
    (trace : List (Configuration Dense.Value (s + q) (s + k))) :
    Dense.AcceptingTrace (compile spec A) (encodedWord spec anchors word) trace ↔
      ∃ originalTrace,
        trace = canonicalPrefixTrace spec A anchors ++ originalTrace.map (simulationState anchors) ∧
        AcceptingTrace A (anchors ∘ spec.constantAnchor) (anchors spec.zeroAnchor) word originalTrace ∧
        (∀ x ∈ word, AnchorDomain spec anchors x.2) ∧
        (∀ st ∈ originalTrace, ∀ i, AnchorDomain spec anchors (st.2 i)) := by
  constructor
  · rintro ⟨last, hr, hf⟩
    rw [input_encodedWord] at hr
    obtain ⟨middle, lt, rt, he, hl, hright⟩ := run_splitAppend _ _ _ _ _ hr
    obtain ⟨hleft, hmiddle⟩ := prefix_run_unique spec A anchors hinc lt middle hl
    rw [hmiddle, prefix_end] at hright
    obtain ⟨originalTrace, originalLast, ht, hlast, hrun, hw, hv⟩ :=
      simulation_run_decode spec A anchors _ word rt last hright
    refine ⟨originalTrace, ?_, ⟨originalLast, hrun, ?_⟩, hw, hv⟩
    · simpa [canonicalPrefixTrace, hleft, ht] using he
    · rw [hlast, simulation_final] at hf
      exact hf
  · rintro ⟨originalTrace, he, ⟨last, hr, hf⟩, hw, hv⟩
    obtain ⟨lt, hprefix⟩ := prefix_run spec A anchors hinc
    have hpEnd : Run (compile spec A) Dense.noConstants
        ((compile spec A).initial, fun _ => none)
        (Dense.inputWord (prefixWord (a := a) spec anchors)) lt
        (prefixState spec A anchors s) := by
      simpa [prefixState, prefixControl, prefixRegisters_complete] using hprefix
    have hlt := (prefix_run_unique spec A anchors hinc lt _ hpEnd).1
    have hright := simulation_run_map spec A anchors hr hw hv
    rw [← prefix_end spec A anchors] at hright
    refine ⟨simulationState anchors last, ?_, ?_⟩
    · rw [input_encodedWord, he]
      simpa [canonicalPrefixTrace, hlt] using run_append hpEnd hright
    · simpa [simulation_final] using hf

end RegisterAutomata.Prefix
