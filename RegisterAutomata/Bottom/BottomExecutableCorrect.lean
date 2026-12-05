import RegisterAutomata.Bottom.BottomExecutable

namespace RegisterAutomata.BottomInteger

theorem executable_symm_input {a q k c : Nat} (A : Automaton a q k c) (zero : Fin c)
    (D : Type) (x : Letter D a) : (executableRename A zero).symm.input D x = x := rfl

theorem executable_trace_forward {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → Int) (zero : Fin c) {w : List (Letter Int a)}
    {tr : List (Configuration Int (q*2^k) k)}
    (h : AcceptingTrace (executableCompile A zero) cs 0 w tr) :
    AcceptingTrace (compile A zero) cs 0 w
      (tr.map ((executableRename A zero).config Int)) := by
  have hi : ((executableRename A zero).input Int : Letter Int a → Letter Int a) = id :=
    funext (executable_input A zero Int)
  simpa only [hi,List.map_id] using (executableRename A zero).acceptingTrace cs 0 h

theorem executable_trace_backward {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → Int) (zero : Fin c) {w : List (Letter Int a)}
    {tr : List (Configuration Int (controlCount q k) k)}
    (h : AcceptingTrace (compile A zero) cs 0 w tr) :
    AcceptingTrace (executableCompile A zero) cs 0 w
      (tr.map ((executableRename A zero).symm.config Int)) := by
  have hi : ((executableRename A zero).symm.input Int : Letter Int a → Letter Int a) = id :=
    funext (executable_symm_input A zero Int)
  simpa only [hi,List.map_id] using (executableRename A zero).symm.acceptingTrace cs 0 h

noncomputable def executableTraceEquiv {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → Int) (zero : Fin c) (w : List (Letter Int a)) :
    {tr // AcceptingTrace (executableCompile A zero) cs 0 w tr} ≃
      {tr // AcceptingTrace (compile A zero) cs 0 w tr} where
  toFun tr := ⟨tr.val.map ((executableRename A zero).config Int), executable_trace_forward A cs zero tr.property⟩
  invFun tr := ⟨tr.val.map ((executableRename A zero).symm.config Int), executable_trace_backward A cs zero tr.property⟩
  left_inv tr := by
    apply Subtype.ext
    simp [List.map_map,Function.comp_def]
  right_inv tr := by
    apply Subtype.ext
    simp [List.map_map,Function.comp_def]

noncomputable def sourceExecutableTraceEquiv {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → Int) (zero : Fin c) (hz : cs zero=0) (w : List (Letter Int a)) :
    {tr // SourceAcceptingTrace A cs w tr} ≃
      {tr // AcceptingTrace (executableCompile A zero) cs 0 w tr} :=
  (acceptingTraceEquiv A cs zero hz w).trans (executableTraceEquiv A cs zero w).symm

theorem executable_unambiguous_iff {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → Int) (zero : Fin c) :
    Unambiguous (executableCompile A zero) cs 0 ↔ Unambiguous (compile A zero) cs 0 := by
  constructor
  · intro h w tr₁ tr₂ h₁ h₂
    have he := h w _ _ (executable_trace_backward A cs zero h₁) (executable_trace_backward A cs zero h₂)
    have hm := congrArg (List.map ((executableRename A zero).config Int)) he
    simpa [List.map_map,Function.comp_def] using hm
  · intro h w tr₁ tr₂ h₁ h₂
    have he := h w _ _ (executable_trace_forward A cs zero h₁) (executable_trace_forward A cs zero h₂)
    have hm := congrArg (List.map ((executableRename A zero).symm.config Int)) he
    simpa [List.map_map,Function.comp_def] using hm

theorem executable_universal_iff {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → Int) (zero : Fin c) :
    Universal (executableCompile A zero) cs 0 ↔ Universal (compile A zero) cs 0 := by
  constructor
  · intro h w; obtain ⟨tr,ht⟩ := h w
    exact ⟨_,executable_trace_forward A cs zero ht⟩
  · intro h w; obtain ⟨tr,ht⟩ := h w
    exact ⟨_,executable_trace_backward A cs zero ht⟩

theorem source_executable_unambiguous_iff {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → Int) (zero : Fin c) (hz : cs zero=0) :
    SourceUnambiguous A cs ↔ Unambiguous (executableCompile A zero) cs 0 :=
  (unambiguous_iff A cs zero hz).trans (executable_unambiguous_iff A cs zero).symm

theorem source_executable_universal_iff {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → Int) (zero : Fin c) (hz : cs zero=0) :
    SourceUniversal A cs ↔ Universal (executableCompile A zero) cs 0 :=
  (universal_iff A cs zero hz).trans (executable_universal_iff A cs zero).symm

end RegisterAutomata.BottomInteger
