import RegisterAutomata.Bottom.BottomWireCompiler

namespace RegisterAutomata.BottomWire
open WireAutomaton

/-- Total raw bottom-source decision program. Its promised-input specification is below. -/
def decide (p : IntegerWire) : Bool := CompactWire.modularDecisionChecked (compileWire p)

theorem compileWire_computable : Computable compileWire := compileWire_primrec.to_comp

theorem decide_primrec : Primrec decide :=
  CompactWire.modularDecisionChecked_primrec.comp compileWire_primrec

theorem decide_computable : Computable decide := decide_primrec.to_comp

theorem decide_eq (I : BottomInteger.Input) : decide (sourceWire I) = I.decide := by
  unfold decide
  rw [compileWire_spec]
  rfl

theorem decide_correct (I : BottomInteger.Input) (hu : I.Unambiguous) :
    decide (sourceWire I) = true ↔ I.Universal := by
  rw [decide_eq]
  exact I.decide_correct hu

/-- Natural-code entry point; invalid decoding uses the fixed default wire. -/
def decideCode (n : Nat) : Bool :=
  decide ((Encodable.decode (α := IntegerWire) n).getD default)

theorem decideCode_primrec : Primrec decideCode := by
  have hd : Primrec (fun n : Nat => (Encodable.decode (α := IntegerWire) n).getD (default : IntegerWire)) :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const default)
  exact (decide_primrec.comp hd).of_eq (fun _ => rfl)

theorem decideCode_computable : Computable decideCode := decideCode_primrec.to_comp

theorem decideCode_correct (I : BottomInteger.Input) (hu : I.Unambiguous) :
    decideCode (Encodable.encode (sourceWire I)) = true ↔ I.Universal := by
  simpa only [decideCode,Encodable.encodek,Option.getD_some] using decide_correct I hu

theorem bottom_universality_primrec :
    ∃ f : Nat → Bool, Primrec f ∧ ∀ I : BottomInteger.Input, I.Unambiguous →
      (f (Encodable.encode (sourceWire I)) = true ↔ I.Universal) :=
  ⟨decideCode,decideCode_primrec,decideCode_correct⟩

end RegisterAutomata.BottomWire
