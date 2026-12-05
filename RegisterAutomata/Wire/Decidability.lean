import RegisterAutomata.Wire.WireIntegerDecision
import RegisterAutomata.Wire.WireFaithful

/-! Decidability by a primitive recursive function.

One statement that bundles:
* an algorithm `f : Nat → Bool`, primitive recursive and hence computable;
* its correctness on every unambiguous integer register automaton
  (arbitrary alphabet, controls, registers, named integer constants, guessed
  registers, zero initialisation, empty word included): `f` answers `true` exactly
  when the automaton is universal over `(Z,<,=)`;
* faithfulness of the natural-number input code that `f` reads: two inputs receive
  the same code exactly when they have the same semantic data.

Unambiguity is the promise of the problem; nothing else is assumed.
-/

namespace RegisterAutomata.WireAutomaton
open RegisterAutomata

theorem universality_decidability :
    ∃ f : Nat → Bool, Primrec f ∧ Computable f ∧
      (∀ I : IntegerInput, I.Unambiguous →
        (f (Encodable.encode (integerWire I)) = true ↔ I.Universal)) ∧
      (∀ I J : IntegerInput,
        Encodable.encode (integerWire I) = Encodable.encode (integerWire J) ↔
          I.toData = J.toData) :=
  ⟨decideIntegerCode, decideIntegerCode_primrec, decideIntegerCode_computable,
    decideIntegerCode_correct,
    fun I J => by rw [Encodable.encode_inj]; exact integerWire_eq_iff I J⟩

end RegisterAutomata.WireAutomaton
