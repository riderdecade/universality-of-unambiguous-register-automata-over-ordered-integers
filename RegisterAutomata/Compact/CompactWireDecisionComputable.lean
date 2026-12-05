import RegisterAutomata.Computability.RawModCheckComputable
import RegisterAutomata.Compact.CompactWirePowerComputable
import RegisterAutomata.Compact.CompactWireDecision

/-! Certificates for the actual compact scalar program on original raw inputs.
The finite tables in its PR proof are not an operational space implementation. -/
namespace RegisterAutomata.CompactWire
open WireAutomaton

theorem initialResidue_primrec : Primrec₂ initialResidue :=
  signedResidue_primrec.comp (squareInitial_primrec.comp Primrec.fst) Primrec.snd

theorem finalResidue_primrec : Primrec₂ finalResidue :=
  signedResidue_primrec.comp (squareFinal_primrec.comp Primrec.fst) Primrec.snd

section Certificate
attribute [local irreducible] squareEntry initialResidue finalResidue pairConfigs RawMod.checkZero

theorem modularCheck_primrec : Primrec modularCheck := by
  have hp : Primrec (fun p : MatrixParams × Nat × Nat => (p.1.1,p.1.2,p.2.2)) :=
    (Primrec.fst.comp Primrec.fst).pair
      ((Primrec.snd.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd))
  have hu : Primrec (fun p : MatrixParams × Nat × Nat => initialResidue (p.1.1,p.1.2,p.2.2) p.2.1) :=
    initialResidue_primrec.comp hp (Primrec.fst.comp Primrec.snd)
  have hv : Primrec (fun p : MatrixParams × Nat × Nat => finalResidue (p.1.1,p.1.2,p.2.2) p.2.1) :=
    finalResidue_primrec.comp hp (Primrec.fst.comp Primrec.snd)
  have hn : Primrec (fun p : MatrixParams => pairConfigs p*pairConfigs p) :=
    Primrec.nat_mul.comp pairConfigs_primrec pairConfigs_primrec
  have hH : Primrec (fun p : MatrixParams => MatrixBound.height (alphabetSize p.1*p.2) p.2) :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (alphabetSize_primrec.comp Primrec.fst) Primrec.snd) (Primrec.const 2))
  have hc := RawMod.checkZero_primrec
    (fun p : MatrixParams => fun i j => squareEntry (p.1,p.2,i,j))
    (fun p : MatrixParams => fun m i => initialResidue (p.1,p.2,i) m)
    (fun p : MatrixParams => fun m i => finalResidue (p.1,p.2,i) m)
    (fun p => pairConfigs p*pairConfigs p) Prod.snd
    (fun p => MatrixBound.height (alphabetSize p.1*p.2) p.2)
    squareFamily_primrec hu hv hn Primrec.snd hH
  exact hc.of_eq (fun _ => rfl)
end Certificate

section DecisionCertificate
attribute [local irreducible] modularCheck controlSize registerCount integerArgs

theorem modularDecision_primrec : Primrec modularDecision := by
  have hL : Primrec (fun v : CompileArgs => Dense.equivalenceBound (controlSize v) (registerCount v) 2 1) :=
    BoundComputable.pairBound_primrec.comp
      ((controlSize_primrec.pair registerCount_primrec).pair (Primrec.const (2,1)))
  have hp : Primrec (fun p : IntegerWire =>
      (integerArgs p,Dense.equivalenceBound (controlSize (integerArgs p)) (registerCount (integerArgs p)) 2 1)) :=
    integerArgs_primrec.pair (hL.comp integerArgs_primrec)
  exact (modularCheck_primrec.comp hp).of_eq (fun _ => rfl)

theorem modularDecisionChecked_primrec : Primrec modularDecisionChecked :=
  Primrec.ite (Primrec.eq.comp (registerPrecheck_primrec.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.const true)) modularDecision_primrec (Primrec.const false)
end DecisionCertificate

theorem modularDecision_computable : Computable modularDecision := modularDecision_primrec.to_comp
theorem modularDecisionChecked_computable : Computable modularDecisionChecked :=
  modularDecisionChecked_primrec.to_comp

/-- A total natural-coded entry point for the NEW compact scalar route.
Malformed codes use the fixed default raw wire; correctness is promised only
on encodings of genuine unambiguous IntegerInput values. -/
def modularDecisionCode (n : Nat) : Bool :=
  modularDecisionChecked ((Encodable.decode (α := IntegerWire) n).getD default)

theorem modularDecisionCode_primrec : Primrec modularDecisionCode := by
  have hd : Primrec (fun n : Nat => (Encodable.decode (α := IntegerWire) n).getD (default : IntegerWire)) :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const default)
  exact (modularDecisionChecked_primrec.comp hd).of_eq (fun _ => rfl)

theorem modularDecisionCode_computable : Computable modularDecisionCode := modularDecisionCode_primrec.to_comp

theorem modularDecisionCode_correct (I : IntegerInput) (hu : I.Unambiguous) :
    modularDecisionCode (Encodable.encode (integerWire I)) = true ↔ I.Universal := by
  simpa only [modularDecisionCode,Encodable.encodek,Option.getD_some] using modularDecisionChecked_correct I hu

theorem compact_integer_universality_primrec :
    ∃ f : Nat → Bool, Primrec f ∧ ∀ I : IntegerInput, I.Unambiguous →
      (f (Encodable.encode (integerWire I)) = true ↔ I.Universal) :=
  ⟨modularDecisionCode,modularDecisionCode_primrec,modularDecisionCode_correct⟩

end RegisterAutomata.CompactWire
