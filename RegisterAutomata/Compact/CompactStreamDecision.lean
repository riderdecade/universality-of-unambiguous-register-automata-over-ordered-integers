import RegisterAutomata.Compact.CompactArithmetic
import RegisterAutomata.Compact.CompactExecutableCorrect
import RegisterAutomata.Dense.DenseStream

/-! Executable compact universality program on the actual structured integer
input, with arithmetic output dimensions and scalar alphabet summation. -/
namespace RegisterAutomata

def IntegerInput.arithmeticCompactAutomaton (I : IntegerInput) :=
  Compact.arithmeticCompile I.coreSpec I.automaton

def IntegerInput.arithmeticCompactChecker (I : IntegerInput) :=
  Compact.arithmeticCompile I.coreSpec (Compact.trivialAutomaton I.alphabetSize I.namedConstantCount)

theorem IntegerInput.arithmetic_compact_pair_correct (I : IntegerInput) (hu : I.Unambiguous) :
    Dense.Unambiguous I.arithmeticCompactAutomaton ∧
      Dense.Unambiguous I.arithmeticCompactChecker ∧
      (Dense.Equivalent I.arithmeticCompactAutomaton I.arithmeticCompactChecker ↔ I.Universal) := by
  refine ⟨Compact.arithmetic_unambiguous I.coreSpec I.automaton
    (I.executable_compact_unambiguous hu),
    Compact.arithmetic_unambiguous I.coreSpec _ I.executable_compact_checker_unambiguous,?_⟩
  exact (Compact.arithmetic_pair_equivalent_iff I.coreSpec I.automaton
    (Compact.trivialAutomaton I.alphabetSize I.namedConstantCount)).trans
    (I.executable_compact_pair_correct hu).2.2

def IntegerInput.decideCompact (I : IntegerInput) : Bool :=
  DenseStream.decideEquivalent I.arithmeticCompactAutomaton I.arithmeticCompactChecker

theorem IntegerInput.decideCompact_correct (I : IntegerInput) (hu : I.Unambiguous) :
    I.decideCompact = true ↔ I.Universal := by
  obtain ⟨ha,hb,he⟩ := I.arithmetic_compact_pair_correct hu
  exact (DenseStream.decideEquivalent_correct _ _ ha hb).trans he

end RegisterAutomata
