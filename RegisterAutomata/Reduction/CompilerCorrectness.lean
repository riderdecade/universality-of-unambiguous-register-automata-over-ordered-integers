import RegisterAutomata.Reduction.ProtocolDecode

namespace RegisterAutomata.Prefix

attribute [local instance] Dense.valueLT

def DomainAcceptingTrace {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) (anchors : Fin s → Rat)
    (word : List (Letter Rat a)) (trace : List (Configuration Rat q k)) : Prop :=
  AcceptingTrace A (anchors ∘ spec.constantAnchor) (anchors spec.zeroAnchor) word trace ∧
    (∀ x ∈ word, AnchorDomain spec anchors x.2) ∧
    (∀ st ∈ trace, ∀ i, AnchorDomain spec anchors (st.2 i))

def DomainUnambiguous {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) (anchors : Fin s → Rat) : Prop :=
  ∀ word t₁ t₂, DomainAcceptingTrace spec A anchors word t₁ →
    DomainAcceptingTrace spec A anchors word t₂ → t₁ = t₂

def DomainUniversal {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) (anchors : Fin s → Rat) : Prop :=
  ∀ word, (∀ x ∈ word, AnchorDomain spec anchors x.2) →
    ∃ trace, DomainAcceptingTrace spec A anchors word trace

theorem compiled_unambiguous {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c)
    (hu : ∀ anchors : Fin s → Rat, StrictMono anchors → DomainUnambiguous spec A anchors) :
    Dense.Unambiguous (compile spec A) := by
  intro word t₁ t₂ h₁ h₂
  obtain ⟨anchors, hinc, originalWord, he⟩ := accepted_word_encoding spec A word t₁ h₁
  rw [he] at h₁ h₂
  obtain ⟨u₁, ht₁, hacc₁⟩ := (encoded_acceptingTrace_iff spec A anchors hinc originalWord t₁).mp h₁
  obtain ⟨u₂, ht₂, hacc₂⟩ := (encoded_acceptingTrace_iff spec A anchors hinc originalWord t₂).mp h₂
  have heq := hu anchors hinc originalWord u₁ u₂ hacc₁ hacc₂
  simp only [ht₁, ht₂, heq]

def unitAutomaton (a c : Nat) : Automaton a 1 0 c where
  initial := ⟨0, by omega⟩
  final := fun _ => true
  guard := fun _ _ _ => .truth

theorem checker_is_compile {a c s : Nat} (spec : CoreSpec s c) :
    checker (a := a) spec = compile spec (unitAutomaton a c) := rfl

theorem unit_accepting {a c : Nat} (constants : Fin c → Rat) (initial : Rat)
    (word : List (Letter Rat a)) :
    ∃ trace, AcceptingTrace (unitAutomaton a c) constants initial word trace := by
  let st : Configuration Rat 1 0 := (⟨0, by omega⟩, fun _ => initial)
  have hr : ∃ trace, Run (unitAutomaton a c) constants st word trace st := by
    induction word with
    | nil => exact ⟨[], .nil _⟩
    | cons x word ih =>
      obtain ⟨trace, hrun⟩ := ih
      exact ⟨st :: trace, .cons True.intro hrun⟩
  obtain ⟨trace, hr⟩ := hr
  exact ⟨trace, st, hr, rfl⟩

theorem unit_trace_unique {a c : Nat} (constants : Fin c → Rat) (initial : Rat)
    (word : List (Letter Rat a)) (t₁ t₂ : List (Configuration Rat 1 0))
    (h₁ : AcceptingTrace (unitAutomaton a c) constants initial word t₁)
    (h₂ : AcceptingTrace (unitAutomaton a c) constants initial word t₂) : t₁ = t₂ := by
  have hlen : t₁.length = t₂.length := (run_length h₁.choose_spec.1).trans (run_length h₂.choose_spec.1).symm
  apply List.ext_get hlen
  intro n h₁ h₂
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · funext i; exact Fin.elim0 i

theorem checker_unambiguous {a c s : Nat} (spec : CoreSpec s c) :
    Dense.Unambiguous (checker (a := a) spec) := by
  rw [checker_is_compile]
  apply compiled_unambiguous
  intro anchors _ word t₁ t₂ h₁ h₂
  exact unit_trace_unique _ _ word t₁ t₂ h₁.1 h₂.1

theorem checker_encoded_accepts_iff {a c s : Nat} (spec : CoreSpec s c)
    (anchors : Fin s → Rat) (hinc : StrictMono anchors) (word : List (Letter Rat a)) :
    Dense.Accepts (checker spec) (encodedWord spec anchors word) ↔
      ∀ x ∈ word, AnchorDomain spec anchors x.2 := by
  rw [checker_is_compile]
  constructor
  · rintro ⟨trace, hr⟩
    obtain ⟨_, _, _, hw, _⟩ := (encoded_acceptingTrace_iff spec (unitAutomaton a c) anchors hinc word trace).mp hr
    exact hw
  · intro hw
    obtain ⟨trace, hr⟩ := unit_accepting (anchors ∘ spec.constantAnchor) (anchors spec.zeroAnchor) word
    refine ⟨_, (encoded_acceptingTrace_iff spec (unitAutomaton a c) anchors hinc word _).mpr
      ⟨trace, rfl, hr, hw, ?_⟩⟩
    intro st _ i
    exact Fin.elim0 i

theorem compiled_equivalent_checker_iff {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) :
    Dense.Equivalent (compile spec A) (checker spec) ↔
      ∀ anchors : Fin s → Rat, StrictMono anchors → DomainUniversal spec A anchors := by
  constructor
  · intro he anchors hinc word hw
    have hc := (checker_encoded_accepts_iff spec anchors hinc word).mpr hw
    obtain ⟨trace, hr⟩ := (he (encodedWord spec anchors word)).mpr hc
    obtain ⟨originalTrace, _, hacc⟩ := (encoded_acceptingTrace_iff spec A anchors hinc word trace).mp hr
    exact ⟨originalTrace, hacc⟩
  · intro hu word
    constructor
    · rintro ⟨trace, hr⟩
      obtain ⟨anchors, hinc, originalWord, he⟩ := accepted_word_encoding spec A word trace hr
      rw [he] at hr ⊢
      obtain ⟨_, _, _, hw, _⟩ := (encoded_acceptingTrace_iff spec A anchors hinc originalWord trace).mp hr
      exact (checker_encoded_accepts_iff spec anchors hinc originalWord).mpr hw
    · rintro ⟨trace, hr⟩
      rw [checker_is_compile] at hr
      obtain ⟨anchors, hinc, originalWord, he⟩ := accepted_word_encoding spec (unitAutomaton a c) word trace hr
      rw [he] at hr ⊢
      obtain ⟨_, _, _, hw, _⟩ := (encoded_acceptingTrace_iff spec (unitAutomaton a c) anchors hinc originalWord trace).mp hr
      obtain ⟨originalTrace, hacc⟩ := hu anchors hinc originalWord hw
      exact ⟨_, (encoded_acceptingTrace_iff spec A anchors hinc originalWord _).mpr
        ⟨originalTrace, rfl, hacc⟩⟩

end RegisterAutomata.Prefix
