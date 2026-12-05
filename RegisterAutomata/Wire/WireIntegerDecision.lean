import RegisterAutomata.Statement.Encoding
import RegisterAutomata.Wire.WireCoreSpec
import RegisterAutomata.Wire.WireChecker
import RegisterAutomata.Wire.WireDecision
import RegisterAutomata.Reduction.CoreCompilerBridge

namespace RegisterAutomata.WireAutomaton

def integerPair (p : IntegerWire) : DecisionArgs :=
  ((compileMachine (coreWire p.1,p.2.1,p.2.2),
    checkerMachine (coreWire p.1,p.2.1)),p.2.1+1)

theorem integerPair_primrec : Primrec integerPair := by
  have hs : Primrec (fun p : IntegerWire => coreWire p.1) := coreWire_primrec.comp Primrec.fst
  have ha : Primrec (fun p : IntegerWire => p.2.1) := Primrec.fst.comp Primrec.snd
  have hm : Primrec (fun p : IntegerWire => p.2.2) := Primrec.snd.comp Primrec.snd
  have hc := compileMachine_primrec.comp (hs.pair (ha.pair hm))
  have ht := checkerMachine_primrec.comp (hs.pair ha)
  exact (hc.pair ht).pair (Primrec.nat_add.comp ha (Primrec.const 1))

theorem integerPair_spec (I : IntegerInput) :
    integerPair (integerWire I) =
      ((encodeMachine (Prefix.compile I.coreSpec I.automaton),
        encodeMachine (Prefix.checker (a := I.alphabetSize) I.coreSpec)),I.alphabetSize+1) := by
  unfold integerPair integerWire
  rw [coreWire_spec]
  change ((compileMachine (compileInput I.coreSpec I.automaton),
    checkerMachine (specWire I.coreSpec,I.alphabetSize)),I.alphabetSize+1) = _
  rw [compileMachine_spec,checkerMachine_spec]

def decideInteger (p : IntegerWire) : Bool := decideEquivalent (integerPair p)

theorem decideInteger_primrec : Primrec decideInteger :=
  decideEquivalent_primrec.comp integerPair_primrec

theorem decideInteger_correct (I : IntegerInput) (hu : I.Unambiguous) :
    decideInteger (integerWire I) = true ↔ I.Universal := by
  obtain ⟨ha,hb,he⟩ := I.compiled_pair_correct hu
  rw [decideInteger,integerPair_spec]
  exact (decideEquivalent_correct _ _ ha hb).trans he

/-- A total single natural-coded program. The promise only constrains valid
encodings of unambiguous inputs; arbitrary other codes still receive a result. -/
def decideIntegerCode (n : Nat) : Bool :=
  decideInteger ((Encodable.decode (α := IntegerWire) n).getD default)

theorem decideIntegerCode_primrec : Primrec decideIntegerCode := by
  have hd : Primrec (fun n : Nat =>
      (Encodable.decode (α := IntegerWire) n).getD (default : IntegerWire)) :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const default)
  exact (decideInteger_primrec.comp hd).of_eq (fun _ => rfl)

theorem decideIntegerCode_computable : Computable decideIntegerCode :=
  decideIntegerCode_primrec.to_comp

theorem decideIntegerCode_correct (I : IntegerInput) (hu : I.Unambiguous) :
    decideIntegerCode (Encodable.encode (integerWire I)) = true ↔ I.Universal := by
  simpa only [decideIntegerCode,Encodable.encodek,Option.getD_some] using decideInteger_correct I hu

theorem integer_universality_computable :
    ∃ f : Nat → Bool, Computable f ∧ ∀ I : IntegerInput, I.Unambiguous →
      (f (Encodable.encode (integerWire I)) = true ↔ I.Universal) :=
  ⟨decideIntegerCode,decideIntegerCode_computable,decideIntegerCode_correct⟩

end RegisterAutomata.WireAutomaton
