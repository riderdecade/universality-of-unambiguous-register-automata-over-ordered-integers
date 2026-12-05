import RegisterAutomata.Bottom.BottomExecutableCorrect
import RegisterAutomata.Model.AppendConstant
import RegisterAutomata.Compact.CompactWireDecision

namespace RegisterAutomata.BottomInteger
attribute [local instance] valueLT

theorem source_append_trace_iff {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → Int) (w : List (Letter Int a)) (tr : List (Configuration Value q k)) :
    SourceAcceptingTrace (AppendConstant.automaton A) (Fin.snoc cs 0) w tr ↔
      SourceAcceptingTrace A cs w tr := by
  have hc : (fun j : Fin (c+1) => (some (Fin.snoc (α := fun _ : Fin (c+1) => Int) cs (0 : Int) j) : Value)) =
      Fin.snoc (α := fun _ : Fin (c+1) => Value) (fun j => some (cs j)) (some 0) := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
  unfold SourceAcceptingTrace
  rw [hc]
  exact AppendConstant.acceptingTrace_iff A (fun j => some (cs j)) (some 0) none _ tr

theorem source_append_unambiguous_iff {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → Int) :
    SourceUnambiguous (AppendConstant.automaton A) (Fin.snoc cs 0) ↔ SourceUnambiguous A cs := by
  simp only [SourceUnambiguous,source_append_trace_iff]

theorem source_append_universal_iff {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → Int) :
    SourceUniversal (AppendConstant.automaton A) (Fin.snoc cs 0) ↔ SourceUniversal A cs := by
  simp only [SourceUniversal,source_append_trace_iff]

/-- Bottom-initial input, with arbitrary finite integer constants; zero need not be named. -/
structure Input where
  alphabetSize : Nat
  controlSize : Nat
  registerCount : Nat
  namedConstantCount : Nat
  alphabet_nonempty : 0 < alphabetSize
  constants : Fin namedConstantCount → Int
  automaton : Automaton alphabetSize controlSize registerCount namedConstantCount

def Input.Unambiguous (I : Input) : Prop := SourceUnambiguous I.automaton I.constants
def Input.Universal (I : Input) : Prop := SourceUniversal I.automaton I.constants

/-- All runtime state numbering is explicit. The added zero has a fresh constant index. -/
def Input.toInteger (I : Input) : IntegerInput where
  alphabetSize := I.alphabetSize
  controlSize := I.controlSize*2^I.registerCount
  registerCount := I.registerCount
  namedConstantCount := I.namedConstantCount+1
  alphabet_nonempty := I.alphabet_nonempty
  constants := Fin.snoc I.constants 0
  zeroName := Fin.last I.namedConstantCount
  zeroName_value := by simp
  automaton := executableCompile (AppendConstant.automaton I.automaton) (Fin.last I.namedConstantCount)

theorem Input.toInteger_unambiguous_iff (I : Input) : I.toInteger.Unambiguous ↔ I.Unambiguous := by
  change RegisterAutomata.Unambiguous (executableCompile (AppendConstant.automaton I.automaton) (Fin.last _))
    (Fin.snoc I.constants 0) 0 ↔ SourceUnambiguous I.automaton I.constants
  rw [← source_executable_unambiguous_iff _ _ _ (by simp)]
  exact source_append_unambiguous_iff _ _

theorem Input.toInteger_universal_iff (I : Input) : I.toInteger.Universal ↔ I.Universal := by
  change RegisterAutomata.Universal (executableCompile (AppendConstant.automaton I.automaton) (Fin.last _))
    (Fin.snoc I.constants 0) 0 ↔ SourceUniversal I.automaton I.constants
  rw [← source_executable_universal_iff _ _ _ (by simp)]
  exact source_append_universal_iff _ _

def Input.decide (I : Input) : Bool :=
  CompactWire.modularDecisionChecked (WireAutomaton.integerWire I.toInteger)

theorem Input.decide_correct (I : Input) (hu : I.Unambiguous) : I.decide = true ↔ I.Universal := by
  exact (CompactWire.modularDecisionChecked_correct I.toInteger (I.toInteger_unambiguous_iff.mpr hu)).trans
    I.toInteger_universal_iff

end RegisterAutomata.BottomInteger
