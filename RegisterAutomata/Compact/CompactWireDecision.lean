import RegisterAutomata.Compact.CompactWireModular
import RegisterAutomata.Encoding.RegisterPrecheck

/-! End-to-end equality for the plain original-wire scalar program.
Its structural executable definition and correctness are proved here. -/
namespace RegisterAutomata.CompactWire
open WireAutomaton

def modularDecision (p : IntegerWire) : Bool :=
  let v := integerArgs p
  modularCheck (v,Dense.equivalenceBound (controlSize v) (registerCount v) 2 1)

theorem modularDecision_spec (I : IntegerInput) :
    modularDecision (integerWire I) = I.decideCompact := by
  unfold modularDecision
  rw [integerArgs_spec,modularCheck_spec]
  rfl

theorem modularDecision_correct (I : IntegerInput) (hu : I.Unambiguous) :
    modularDecision (integerWire I) = true ↔ I.Universal := by
  rw [modularDecision_spec]
  exact I.decideCompact_correct hu

def modularDecisionChecked (p : IntegerWire) : Bool :=
  if registerPrecheck p.2.2 then modularDecision p else false

theorem modularDecisionChecked_spec (I : IntegerInput) :
    modularDecisionChecked (integerWire I) = I.decideCompactChecked := by
  unfold modularDecisionChecked IntegerInput.decideCompactChecked
  rw [modularDecision_spec]
  rfl

theorem modularDecisionChecked_correct (I : IntegerInput) (hu : I.Unambiguous) :
    modularDecisionChecked (integerWire I) = true ↔ I.Universal := by
  rw [modularDecisionChecked_spec]
  exact I.decideCompactChecked_correct hu

end RegisterAutomata.CompactWire
