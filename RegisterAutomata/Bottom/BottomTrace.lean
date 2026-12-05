import RegisterAutomata.Bottom.BottomAutomaton

namespace RegisterAutomata.BottomInteger
attribute [local instance] valueLT

/-- The source word alphabet contains integers only, not bottom. -/
def SourceAcceptingTrace {a q k c : Nat} (A : Automaton a q k c) (cs : Fin c → Int)
    (word : List (Letter Int a)) (trace : List (Configuration Value q k)) : Prop :=
  AcceptingTrace A (fun j => some (cs j)) none (word.map (mapLetter some)) trace

def SourceUnambiguous {a q k c : Nat} (A : Automaton a q k c) (cs : Fin c → Int) : Prop :=
  ∀ word tr₁ tr₂, SourceAcceptingTrace A cs word tr₁ →
    SourceAcceptingTrace A cs word tr₂ → tr₁ = tr₂

def SourceUniversal {a q k c : Nat} (A : Automaton a q k c) (cs : Fin c → Int) : Prop :=
  ∀ word, ∃ trace, SourceAcceptingTrace A cs word trace

theorem run_encode {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → Int) (zero : Fin c) (hz : cs zero = 0)
    {word : List (Letter Int a)} {s last : Configuration Value q k}
    {trace : List (Configuration Value q k)}
    (h : Run A (fun j => some (cs j)) s (word.map (mapLetter some)) trace last) :
    Run (compile A zero) cs (encodeConfiguration s) word
      (trace.map encodeConfiguration) (encodeConfiguration last) := by
  induction word generalizing s trace last with
  | nil => cases h; exact .nil _
  | cons x word ih =>
      cases h with
      | cons hs hr =>
          exact .cons ((step_encode_iff A cs zero hz _ _ x).mpr hs) (ih hr)

theorem run_decode {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → Int) (zero : Fin c) (hz : cs zero = 0)
    {word : List (Letter Int a)} {s last : Configuration Int (controlCount q k) k}
    {trace : List (Configuration Int (controlCount q k) k)}
    (h : Run (compile A zero) cs s word trace last) :
    Run A (fun j => some (cs j)) (decodeConfiguration s) (word.map (mapLetter some))
      (trace.map decodeConfiguration) (decodeConfiguration last) := by
  induction h with
  | nil => exact .nil _
  | cons hs hr ih => exact .cons ((step_decode_iff A cs zero hz _ _ _).mp hs).2.2 ih

theorem run_canonical {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → Int) (zero : Fin c) (hz : cs zero = 0)
    {word : List (Letter Int a)} {s last : Configuration Int (controlCount q k) k}
    {trace : List (Configuration Int (controlCount q k) k)}
    (h : Run (compile A zero) cs s word trace last) (hs : CanonicalConfiguration s) :
    CanonicalConfiguration last ∧ ∀ t ∈ trace, CanonicalConfiguration t := by
  induction h with
  | nil => exact ⟨hs, by simp⟩
  | cons hstep hr ih =>
      have ht := ((step_decode_iff A cs zero hz _ _ _).mp hstep).2.1
      obtain ⟨hl, hall⟩ := ih ht
      exact ⟨hl, by simpa only [List.mem_cons, forall_eq_or_imp] using And.intro ht hall⟩

theorem decode_encode_trace {q k : Nat} (tr : List (Configuration Value q k)) :
    (tr.map encodeConfiguration).map decodeConfiguration = tr := by
  simp [List.map_map, Function.comp_def, decodeConfiguration_encode]

theorem encode_decode_trace {q k : Nat}
    (tr : List (Configuration Int (controlCount q k) k))
    (h : ∀ t ∈ tr, CanonicalConfiguration t) :
    (tr.map decodeConfiguration).map encodeConfiguration = tr := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id tr]
  apply List.map_congr_left
  intro t ht
  exact encodeConfiguration_decode t (h t ht)

theorem acceptingTrace_encode {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → Int) (zero : Fin c) (hz : cs zero = 0)
    {word : List (Letter Int a)} {trace : List (Configuration Value q k)}
    (h : SourceAcceptingTrace A cs word trace) :
    AcceptingTrace (compile A zero) cs 0 word (trace.map encodeConfiguration) := by
  obtain ⟨last, hr, hf⟩ := h
  refine ⟨encodeConfiguration last, ?_, ?_⟩
  · simpa only [compile_initial A zero] using run_encode A cs zero hz hr
  · simpa only [compile_final] using hf

theorem acceptingTrace_decode {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → Int) (zero : Fin c) (hz : cs zero = 0)
    {word : List (Letter Int a)} {trace : List (Configuration Int (controlCount q k) k)}
    (h : AcceptingTrace (compile A zero) cs 0 word trace) :
    SourceAcceptingTrace A cs word (trace.map decodeConfiguration) := by
  obtain ⟨last, hr, hf⟩ := h
  refine ⟨decodeConfiguration last, ?_, hf⟩
  have hi : decodeConfiguration ((compile A zero).initial, fun _ => (0 : Int)) =
      (A.initial, fun _ => (none : Value)) := by
    rw [← compile_initial, decodeConfiguration_encode]
  simpa only [hi] using run_decode A cs zero hz hr

theorem acceptingTrace_canonical {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → Int) (zero : Fin c) (hz : cs zero = 0)
    {word : List (Letter Int a)} {trace : List (Configuration Int (controlCount q k) k)}
    (h : AcceptingTrace (compile A zero) cs 0 word trace) :
    ∀ t ∈ trace, CanonicalConfiguration t := by
  obtain ⟨last, hr, _⟩ := h
  apply (run_canonical A cs zero hz hr ?_).2
  rw [← compile_initial]
  exact encodeConfiguration_canonical _

/-- An actual inverse pair of functions on complete accepting traces. -/
noncomputable def acceptingTraceEquiv {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → Int) (zero : Fin c) (hz : cs zero = 0) (word : List (Letter Int a)) :
    {tr // SourceAcceptingTrace A cs word tr} ≃
      {tr // AcceptingTrace (compile A zero) cs 0 word tr} where
  toFun tr := ⟨tr.1.map encodeConfiguration, acceptingTrace_encode A cs zero hz tr.2⟩
  invFun tr := ⟨tr.1.map decodeConfiguration, acceptingTrace_decode A cs zero hz tr.2⟩
  left_inv tr := Subtype.ext (decode_encode_trace tr.1)
  right_inv tr := Subtype.ext (encode_decode_trace tr.1 (acceptingTrace_canonical A cs zero hz tr.2))

theorem unambiguous_iff {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → Int) (zero : Fin c) (hz : cs zero = 0) :
    SourceUnambiguous A cs ↔ Unambiguous (compile A zero) cs 0 := by
  constructor
  · intro h word tr₁ tr₂ h₁ h₂
    have he := h word _ _ (acceptingTrace_decode A cs zero hz h₁) (acceptingTrace_decode A cs zero hz h₂)
    have hm := congrArg (List.map encodeConfiguration) he
    simpa only [encode_decode_trace _ (acceptingTrace_canonical A cs zero hz h₁),
      encode_decode_trace _ (acceptingTrace_canonical A cs zero hz h₂)] using hm
  · intro h word tr₁ tr₂ h₁ h₂
    have he := h word _ _ (acceptingTrace_encode A cs zero hz h₁) (acceptingTrace_encode A cs zero hz h₂)
    have hm := congrArg (List.map decodeConfiguration) he
    simpa only [decode_encode_trace] using hm

theorem universal_iff {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → Int) (zero : Fin c) (hz : cs zero = 0) :
    SourceUniversal A cs ↔ Universal (compile A zero) cs 0 := by
  constructor
  · intro h word
    obtain ⟨tr, ht⟩ := h word
    exact ⟨_, acceptingTrace_encode A cs zero hz ht⟩
  · intro h word
    obtain ⟨tr, ht⟩ := h word
    exact ⟨_, acceptingTrace_decode A cs zero hz ht⟩

end RegisterAutomata.BottomInteger
