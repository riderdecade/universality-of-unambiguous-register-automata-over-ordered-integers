import RegisterAutomata.Compact.CompactWireBoundary
import RegisterAutomata.Wire.WireIntegerDecision

namespace RegisterAutomata.CompactWire
open WireAutomaton

def integerArgs (p : IntegerWire) : CompileArgs := (coreWire p.1,p.2.1,p.2.2)

theorem integerArgs_primrec : Primrec integerArgs :=
  (coreWire_primrec.comp Primrec.fst).pair Primrec.snd

theorem integerArgs_spec (I : IntegerInput) :
    integerArgs (integerWire I) = compileInput I.coreSpec I.automaton := by
  unfold integerArgs integerWire compileInput
  rw [coreWire_spec]

end RegisterAutomata.CompactWire
