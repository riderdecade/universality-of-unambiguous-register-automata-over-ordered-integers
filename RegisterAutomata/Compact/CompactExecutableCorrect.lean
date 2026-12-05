import RegisterAutomata.Compact.CompactExecutable
import RegisterAutomata.Model.ControlRename

namespace RegisterAutomata.Compact

noncomputable def executableRename {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) : ControlRename (executableCompile spec A) (compactCompile spec A) where
  control := executableStateRename q k s
  letter := executableLetterRename a s
  initial := executable_initial_rename spec A
  final := executable_final_rename spec A
  guard p x t := executable_guard_rename spec A p t x

theorem executable_acceptingTrace_iff {D : Type} [LT D] {a q k c s : Nat}
    (spec : Prefix.CoreSpec s c) (A : Automaton a q k c) (cs : Fin 0 → D) (z : D)
    (w : List (Letter D (inputCount a s+1)))
    (tr : List (Configuration D (simCount q k s+1) (k+1))) :
    AcceptingTrace (executableCompile spec A) cs z w tr ↔
      AcceptingTrace (compactCompile spec A) cs z
        (w.map ((executableRename spec A).input D))
        (tr.map ((executableRename spec A).config D)) :=
  (executableRename spec A).acceptingTrace_iff cs z w tr

theorem executable_pair_equivalent_iff {a q r k j c s : Nat}
    (spec : Prefix.CoreSpec s c) (A : Automaton a q k c) (B : Automaton a r j c) :
    Dense.Equivalent (executableCompile spec A) (executableCompile spec B) ↔
      Dense.Equivalent (compactCompile spec A) (compactCompile spec B) := by
  let ea := executableRename spec A
  let eb := executableRename spec B
  have hi : eb.input Rat = ea.input Rat := rfl
  constructor
  · intro h w
    have hh := h (w.map (ea.symm.input Rat))
    rw [ea.denseAccepts_iff,eb.denseAccepts_iff,hi] at hh
    simpa [List.map_map,Function.comp_def] using hh
  · intro h w
    rw [ea.denseAccepts_iff,eb.denseAccepts_iff,hi]
    exact h _

end RegisterAutomata.Compact

namespace RegisterAutomata

def IntegerInput.executableCompactAutomaton (I : IntegerInput) :=
  Compact.executableCompile I.coreSpec I.automaton

def IntegerInput.executableCompactChecker (I : IntegerInput) :=
  Compact.executableCompile I.coreSpec (Compact.trivialAutomaton I.alphabetSize I.namedConstantCount)

theorem IntegerInput.executable_compact_unambiguous (I : IntegerInput) (hu : I.Unambiguous) :
    Dense.Unambiguous I.executableCompactAutomaton :=
  (Compact.executableRename I.coreSpec I.automaton).denseUnambiguous (I.compact_unambiguous hu)

theorem IntegerInput.executable_compact_checker_unambiguous (I : IntegerInput) :
    Dense.Unambiguous I.executableCompactChecker :=
  (Compact.executableRename I.coreSpec (Compact.trivialAutomaton I.alphabetSize I.namedConstantCount)).denseUnambiguous
    I.compact_checker_unambiguous

theorem IntegerInput.executable_compact_pair_correct (I : IntegerInput) (hu : I.Unambiguous) :
    Dense.Unambiguous I.executableCompactAutomaton ∧
      Dense.Unambiguous I.executableCompactChecker ∧
      (Dense.Equivalent I.executableCompactAutomaton I.executableCompactChecker ↔ I.Universal) := by
  refine ⟨I.executable_compact_unambiguous hu,I.executable_compact_checker_unambiguous,?_⟩
  exact (Compact.executable_pair_equivalent_iff I.coreSpec I.automaton
    (Compact.trivialAutomaton I.alphabetSize I.namedConstantCount)).trans (I.compact_pair_correct hu).2.2

end RegisterAutomata
