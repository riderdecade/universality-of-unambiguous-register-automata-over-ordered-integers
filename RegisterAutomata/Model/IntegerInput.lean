import RegisterAutomata.Statement.Input
import RegisterAutomata.Model.Lemmas

namespace RegisterAutomata

def IntegerInput.AnswerCorrect (I : IntegerInput) (answer : Bool) : Prop :=
  answer = true ↔ I.Universal

theorem IntegerInput.empty_word_iff (I : IntegerInput) :
    Accepts I.automaton I.constants (0 : Int) [] ↔
      I.automaton.final I.automaton.initial = true :=
  accepts_nil_iff I.automaton I.constants 0

end RegisterAutomata
