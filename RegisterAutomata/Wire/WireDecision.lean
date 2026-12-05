import RegisterAutomata.Wire.WireBounded
import RegisterAutomata.Computability.BoundComputable

namespace RegisterAutomata.WireAutomaton

def pairBound (p : Machine × Machine) : Nat :=
  OrderedAtoms.configBound p.2.1.1 p.2.1.2.1 +
    OrderedAtoms.configBound p.1.1.1 p.1.1.2.1

theorem pairBound_primrec : Primrec pairBound := by
  have ha : Primrec (fun p : Machine × Machine => p.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun p : Machine × Machine => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  exact Primrec.nat_add.comp
    (BoundComputable.configBound_primrec.comp (Primrec.fst.comp hb)
      (Primrec.fst.comp (Primrec.snd.comp hb)))
    (BoundComputable.configBound_primrec.comp (Primrec.fst.comp ha)
      (Primrec.fst.comp (Primrec.snd.comp ha)))

abbrev DecisionArgs := (Machine × Machine) × Nat

def decideEquivalent (p : DecisionArgs) : Bool := checkBounded (p.1,p.2,pairBound p.1)

theorem decideEquivalent_primrec : Primrec decideEquivalent :=
  checkBounded_primrec.comp
    (Primrec.fst.pair (Primrec.snd.pair (pairBound_primrec.comp Primrec.fst)))

theorem decideEquivalent_correct {a q k q' k' : Nat}
    (A : Automaton a q k 0) (B : Automaton a q' k' 0)
    (hA : Dense.Unambiguous A) (hB : Dense.Unambiguous B) :
    decideEquivalent ((encodeMachine A,encodeMachine B),a) = true ↔ Dense.Equivalent A B := by
  rw [decideEquivalent, checkBounded_eq_dense A B hA hB]
  exact Dense.checkBounded_equivalence A B hA hB

/-- Natural-number input with the standard primitive-recursive product/list codec.
    Malformed codes receive arbitrary total behavior, as allowed by the promise. -/
def decideCode (n : Nat) : Bool :=
  decideEquivalent ((Encodable.decode (α := DecisionArgs) n).getD default)

theorem decideCode_primrec : Primrec decideCode := by
  have hd : Primrec (fun n : Nat =>
      (Encodable.decode (α := DecisionArgs) n).getD (default : DecisionArgs)) :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const default)
  exact (decideEquivalent_primrec.comp hd).of_eq (fun _ => rfl)

theorem decideCode_computable : Computable decideCode := decideCode_primrec.to_comp

theorem decideCode_correct {a q k q' k' : Nat}
    (A : Automaton a q k 0) (B : Automaton a q' k' 0)
    (hA : Dense.Unambiguous A) (hB : Dense.Unambiguous B) :
    decideCode (Encodable.encode (((encodeMachine A,encodeMachine B),a) : DecisionArgs)) = true ↔
      Dense.Equivalent A B := by
  simpa only [decideCode, Encodable.encodek, Option.getD_some] using
    decideEquivalent_correct A B hA hB

end RegisterAutomata.WireAutomaton
