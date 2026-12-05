import RegisterAutomata.Statement.Automaton

/-!
# Inputs of the decision problem

Automata over the integers with order and finitely many named constants. All
registers start at 0.
-/

namespace RegisterAutomata

/-- A finite description of an input automaton over the ordered integers: its
dimensions, the values of its named constants (one of which names 0) and the
automaton itself. -/
structure IntegerInput where
  alphabetSize : Nat
  controlSize : Nat
  registerCount : Nat
  namedConstantCount : Nat
  alphabet_nonempty : 0 < alphabetSize
  constants : Fin namedConstantCount → Int
  zeroName : Fin namedConstantCount
  zeroName_value : constants zeroName = 0
  automaton : Automaton alphabetSize controlSize registerCount namedConstantCount

def IntegerInput.Unambiguous (I : IntegerInput) : Prop :=
  RegisterAutomata.Unambiguous I.automaton I.constants (0 : Int)

def IntegerInput.Universal (I : IntegerInput) : Prop :=
  RegisterAutomata.Universal I.automaton I.constants (0 : Int)

end RegisterAutomata
