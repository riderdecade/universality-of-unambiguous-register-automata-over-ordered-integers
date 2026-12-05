import RegisterAutomata.Reduction.CorePrefixAdapter
import RegisterAutomata.Reduction.CompilerCorrectness
import RegisterAutomata.Model.TraceTransport

namespace RegisterAutomata.Prefix

variable {X : Type} [LinearOrder X] {s c : Nat}

def bridgeTo (spec : CoreSpec s c) (anchors : Fin s → Rat)
    (E : X ≃o AnchorData spec anchors) (x : X) : Rat := (E x).val

noncomputable def bridgeFrom (spec : CoreSpec s c) (anchors : Fin s → Rat)
    (E : X ≃o AnchorData spec anchors) (initial : X) (y : Rat) : X := by
  classical
  exact if h : AnchorDomain spec anchors y then E.symm ⟨y,h⟩ else initial

theorem bridgeFrom_to (spec : CoreSpec s c) (anchors : Fin s → Rat)
    (E : X ≃o AnchorData spec anchors) (initial x : X) :
    bridgeFrom spec anchors E initial (bridgeTo spec anchors E x) = x := by
  classical
  unfold bridgeFrom bridgeTo
  rw [dif_pos (E x).property]
  exact E.symm_apply_apply x

theorem bridgeTo_from (spec : CoreSpec s c) (anchors : Fin s → Rat)
    (E : X ≃o AnchorData spec anchors) (initial : X) (y : Rat)
    (hy : AnchorDomain spec anchors y) :
    bridgeTo spec anchors E (bridgeFrom spec anchors E initial y) = y := by
  classical
  unfold bridgeFrom bridgeTo
  rw [dif_pos hy]
  exact congrArg Subtype.val (E.apply_symm_apply ⟨y,hy⟩)

theorem bridgeFrom_injective_on (spec : CoreSpec s c) (anchors : Fin s → Rat)
    (E : X ≃o AnchorData spec anchors) (initial : X)
    (x y : Rat) (hx : AnchorDomain spec anchors x) (hy : AnchorDomain spec anchors y)
    (he : bridgeFrom spec anchors E initial x = bridgeFrom spec anchors E initial y) : x = y := by
  have h := congrArg (bridgeTo spec anchors E) he
  simpa only [bridgeTo_from spec anchors E initial x hx, bridgeTo_from spec anchors E initial y hy] using h

theorem bridgeFrom_lt_iff (spec : CoreSpec s c) (anchors : Fin s → Rat)
    (E : X ≃o AnchorData spec anchors) (initial : X)
    (x y : Rat) (hx : AnchorDomain spec anchors x) (hy : AnchorDomain spec anchors y) :
    bridgeFrom spec anchors E initial x < bridgeFrom spec anchors E initial y ↔ x < y := by
  classical
  simp only [bridgeFrom, dif_pos hx, dif_pos hy]
  exact E.symm.lt_iff_lt

/-- Full trace transport between a genuine ordered domain and the compiler's
restricted rational semantics. The arbitrary default outside the domain is never used. -/
theorem domain_transport {a q k : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) (anchors : Fin s → Rat)
    (E : X ≃o AnchorData spec anchors) (constants : Fin c → X) (initial : X)
    (hc : ∀ j, bridgeTo spec anchors E (constants j) = anchors (spec.constantAnchor j))
    (hi : bridgeTo spec anchors E initial = anchors spec.zeroAnchor) :
    (Unambiguous A constants initial → DomainUnambiguous spec A anchors) ∧
    (Universal A constants initial ↔ DomainUniversal spec A anchors) := by
  classical
  let f := bridgeTo spec anchors E
  let r := bridgeFrom spec anchors E initial
  let P := AnchorDomain spec anchors
  have hfP : ∀ x, P (f x) := fun x => (E x).property
  have hfi : Function.Injective f := fun x y h => E.injective (Subtype.ext h)
  have hfl : ∀ x y, f x < f y ↔ x < y := fun _ _ => E.lt_iff_lt
  have hrfi : ∀ x, r (f x) = x := bridgeFrom_to spec anchors E initial
  have hfro : ∀ y, P y → f (r y) = y := bridgeTo_from spec anchors E initial
  have hri := bridgeFrom_injective_on spec anchors E initial
  have hrl := bridgeFrom_lt_iff spec anchors E initial
  have hcP : ∀ j, P (anchors (spec.constantAnchor j)) := by
    intro j
    rw [← hc j]
    exact hfP _
  have hiP : P (anchors spec.zeroAnchor) := by rw [← hi]; exact hfP _
  have hfi0 : f initial = anchors spec.zeroAnchor := hi
  have hfc : f ∘ constants = anchors ∘ spec.constantAnchor := funext hc
  have hrc : r ∘ (anchors ∘ spec.constantAnchor) = constants := by
    funext j
    change r (anchors (spec.constantAnchor j)) = constants j
    rw [← hc j]
    exact hrfi _
  have hri0 : r (anchors spec.zeroAnchor) = initial := by rw [← hi]; exact hrfi _
  have map_back (word : List (Letter X a)) :
      (word.map (mapLetter f)).map (mapLetter r) = word := by
    rw [List.map_map]
    apply (list_map_eq_self_iff _ _).mpr
    intro x _
    exact Prod.ext rfl (hrfi x.2)
  have map_forth (word : List (Letter Rat a)) (hw : ∀ x ∈ word, P x.2) :
      (word.map (mapLetter r)).map (mapLetter f) = word := by
    rw [List.map_map]
    apply (list_map_eq_self_iff _ _).mpr
    intro x hx
    exact Prod.ext rfl (hfro x.2 (hw x hx))
  have pull (word : List (Letter Rat a)) (trace : List (Configuration Rat q k))
      (h : DomainAcceptingTrace spec A anchors word trace) :
      AcceptingTrace A constants initial (word.map (mapLetter r))
        (trace.map (mapConfiguration r)) := by
    have hr := acceptingTrace_map_on h.1 P r hri hrl hcP hiP h.2.1 h.2.2
    simpa only [hrc, hri0] using hr
  have push (word : List (Letter X a)) (trace : List (Configuration X q k))
      (h : AcceptingTrace A constants initial word trace) :
      DomainAcceptingTrace spec A anchors (word.map (mapLetter f))
        (trace.map (mapConfiguration f)) := by
    refine ⟨?_, ?_, ?_⟩
    · have hr := acceptingTrace_map h f hfi hfl
      simpa only [hfc, hfi0] using hr
    · intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact hfP _
    · intro st hs i
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
      exact hfP _
  constructor
  · intro hu word t1 t2 h1 h2
    have ht := hu (word.map (mapLetter r)) _ _ (pull word t1 h1) (pull word t2 h2)
    exact trace_map_injective_on P r hri h1.2.2 h2.2.2 ht
  · constructor
    · intro hu word hw
      obtain ⟨trace, ht⟩ := hu (word.map (mapLetter r))
      have hp := push _ trace ht
      rw [map_forth word hw] at hp
      exact ⟨_, hp⟩
    · intro hu word
      have hw : ∀ x ∈ word.map (mapLetter f), P x.2 := by
        intro x hx
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        exact hfP _
      obtain ⟨trace, ht⟩ := hu (word.map (mapLetter f)) hw
      have hp := pull _ trace ht
      rw [map_back word] at hp
      exact ⟨_, hp⟩

end RegisterAutomata.Prefix

namespace RegisterAutomata

theorem IntegerInput.core_domain_transport (I : IntegerInput)
    (anchors : Fin I.coreSize → Rat) (ha : StrictMono anchors) :
    (RegisterAutomata.Unambiguous I.automaton (coreInt (-I.coreRadius) I.coreRadius ∘ I.constants)
      (coreInt (-I.coreRadius) I.coreRadius 0) →
      Prefix.DomainUnambiguous I.coreSpec I.automaton anchors) ∧
    (RegisterAutomata.Universal I.automaton (coreInt (-I.coreRadius) I.coreRadius ∘ I.constants)
      (coreInt (-I.coreRadius) I.coreRadius 0) ↔
      Prefix.DomainUniversal I.coreSpec I.automaton anchors) := by
  obtain ⟨E, hzero, hconstant⟩ := I.core_prefix_orderIso anchors ha
  exact Prefix.domain_transport I.coreSpec I.automaton anchors E _ _ hconstant hzero

theorem IntegerInput.compiled_unambiguous (I : IntegerInput) (hu : I.Unambiguous) :
    Dense.Unambiguous (Prefix.compile I.coreSpec I.automaton) := by
  apply Prefix.compiled_unambiguous
  intro anchors ha
  apply (I.core_domain_transport anchors ha).1
  have hp := I.coreRadius_nonneg
  have hn : -I.coreRadius ≤ 0 := neg_nonpos.mpr hp
  exact core_unambiguous_of_integer (hn.trans hp) hn hp I.automaton I.constants
    I.constants_in_core hu

theorem IntegerInput.universal_iff_compiled_equivalent (I : IntegerInput)
    (hu : I.Unambiguous) :
    I.Universal ↔ Dense.Equivalent (Prefix.compile I.coreSpec I.automaton)
      (Prefix.checker (a := I.alphabetSize) I.coreSpec) := by
  rw [Prefix.compiled_equivalent_checker_iff]
  constructor
  · intro h anchors ha
    exact (I.core_domain_transport anchors ha).2.mp ((I.universality_core_equivalence hu).mp h)
  · intro h
    apply (I.universality_core_equivalence hu).mpr
    exact (I.core_domain_transport I.coreTuple I.coreTuple_strictMono).2.mpr
      (h I.coreTuple I.coreTuple_strictMono)

/-- The actual finite compiler pair satisfies the dense unambiguity promise and
encodes integer universality as equivalence. No dense equivalence decider is assumed. -/
theorem IntegerInput.compiled_pair_correct (I : IntegerInput) (hu : I.Unambiguous) :
    Dense.Unambiguous (Prefix.compile I.coreSpec I.automaton) ∧
    Dense.Unambiguous (Prefix.checker (a := I.alphabetSize) I.coreSpec) ∧
    (Dense.Equivalent (Prefix.compile I.coreSpec I.automaton)
      (Prefix.checker (a := I.alphabetSize) I.coreSpec) ↔ I.Universal) :=
  ⟨I.compiled_unambiguous hu, Prefix.checker_unambiguous I.coreSpec,
    (I.universal_iff_compiled_equivalent hu).symm⟩

end RegisterAutomata
