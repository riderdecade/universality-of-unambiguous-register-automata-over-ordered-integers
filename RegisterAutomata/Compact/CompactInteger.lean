import RegisterAutomata.Compact.CompactChecker
import RegisterAutomata.Reduction.CorePrefixAdapter

/-! The new compact single-anchor compiler instantiated on actual integer
inputs. CorePrefixAdapter supplies only the arithmetic finite indices here;
no theorem about the old many-anchor compiler is used. -/
namespace RegisterAutomata

theorem IntegerInput.compact_upper (I : IntegerInput) :
    Compact.upper (-I.coreRadius) I.coreSize = I.coreRadius := by
  simp only [Compact.upper, IntegerInput.coreSize, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one, I.coreRadius_cast]
  ring

theorem IntegerInput.compact_zero_value (I : IntegerInput) :
    (Compact.sourceInitial I.coreSpec (-I.coreRadius)).val = (0 : Rat) := by
  change ((-I.coreRadius : Int) : Rat) + (I.coreSpec.zeroAnchor.val : Rat) = 0
  have h : (I.coreSpec.zeroAnchor.val : Int) = I.coreRadius := by
    simpa only [IntegerInput.coreSpec,zero_add] using I.coreIndex_value 0
      (show -I.coreRadius ≤ 0 ∧ 0 ≤ I.coreRadius by have := I.coreRadius_nonneg; omega)
  exact_mod_cast (show -I.coreRadius + (I.coreSpec.zeroAnchor.val : Int) = 0 by omega)

theorem IntegerInput.compact_constant_value (I : IntegerInput)
    (j : Fin I.namedConstantCount) :
    (Compact.sourceConstants I.coreSpec (-I.coreRadius) j).val = (I.constants j : Rat) := by
  change ((-I.coreRadius : Int) : Rat) + (I.coreSpec.constantAnchor j).val = (I.constants j : Rat)
  have h : ((I.coreSpec.constantAnchor j).val : Int) = I.constants j + I.coreRadius :=
    I.coreIndex_value (I.constants j) (I.constants_in_core j)
  exact_mod_cast (show -I.coreRadius + ((I.coreSpec.constantAnchor j).val : Int) = I.constants j by omega)

theorem IntegerInput.compact_sourceInitial (I : IntegerInput) :
    Compact.sourceInitial I.coreSpec (-I.coreRadius) =
      coreInt (-I.coreRadius) (Compact.upper (-I.coreRadius) I.coreSize) 0 :=
  Subtype.ext I.compact_zero_value

theorem IntegerInput.compact_sourceConstants (I : IntegerInput) :
    Compact.sourceConstants I.coreSpec (-I.coreRadius) =
      coreInt (-I.coreRadius) (Compact.upper (-I.coreRadius) I.coreSize) ∘ I.constants := by
  funext j
  exact Subtype.ext (I.compact_constant_value j)

theorem IntegerInput.compact_source_unambiguous (I : IntegerInput) (hu : I.Unambiguous) :
    RegisterAutomata.Unambiguous I.automaton (Compact.sourceConstants I.coreSpec (-I.coreRadius))
      (Compact.sourceInitial I.coreSpec (-I.coreRadius)) := by
  rw [I.compact_sourceConstants,I.compact_sourceInitial]
  have hp := I.coreRadius_nonneg
  have hz : -I.coreRadius ≤ 0 := neg_nonpos.mpr hp
  apply core_unambiguous_of_integer (l := -I.coreRadius)
    (h := Compact.upper (-I.coreRadius) I.coreSize)
  · rw [I.compact_upper]; exact hz.trans hp
  · exact hz
  · rw [I.compact_upper]; exact hp
  · intro j; simpa only [I.compact_upper] using I.constants_in_core j
  · exact hu

theorem IntegerInput.compact_source_universal_iff (I : IntegerInput) (hu : I.Unambiguous) :
    I.Universal ↔ RegisterAutomata.Universal I.automaton
      (Compact.sourceConstants I.coreSpec (-I.coreRadius))
      (Compact.sourceInitial I.coreSpec (-I.coreRadius)) := by
  rw [I.compact_sourceConstants,I.compact_sourceInitial]
  have hp := I.coreRadius_nonneg
  have hz : -I.coreRadius ≤ 0 := neg_nonpos.mpr hp
  apply integer_universal_iff_core (l := -I.coreRadius)
    (h := Compact.upper (-I.coreRadius) I.coreSize)
  · rw [I.compact_upper]; exact hz.trans hp
  · exact hz
  · rw [I.compact_upper]; exact hp
  · intro j; simpa only [I.compact_upper] using I.constants_in_core j
  · exact hu

noncomputable def IntegerInput.compactAutomaton (I : IntegerInput) :=
  Compact.compactCompile I.coreSpec I.automaton

noncomputable def IntegerInput.compactChecker (I : IntegerInput) :=
  Compact.validChecker (a := I.alphabetSize) I.coreSpec

theorem IntegerInput.compact_unambiguous (I : IntegerInput) (hu : I.Unambiguous) :
    Dense.Unambiguous I.compactAutomaton :=
  Compact.compiled_unambiguous I.coreSpec I.automaton (-I.coreRadius)
    (I.compact_source_unambiguous hu)

theorem IntegerInput.compact_checker_unambiguous (I : IntegerInput) :
    Dense.Unambiguous I.compactChecker := Compact.checker_unambiguous I.coreSpec (-I.coreRadius)

theorem IntegerInput.universal_iff_compact_equivalent (I : IntegerInput) (hu : I.Unambiguous) :
    I.Universal ↔ Dense.Equivalent I.compactAutomaton I.compactChecker :=
  (I.compact_source_universal_iff hu).trans
    (Compact.equivalent_checker_iff_universal I.coreSpec I.automaton (-I.coreRadius)).symm

/-- The actual integer input, including zero and all named constants, is
reduced to the new compact pair. This is a semantic theorem; finite-codec
computability and machine-space complexity are separate obligations. -/
theorem IntegerInput.compact_pair_correct (I : IntegerInput) (hu : I.Unambiguous) :
    Dense.Unambiguous I.compactAutomaton ∧ Dense.Unambiguous I.compactChecker ∧
      (Dense.Equivalent I.compactAutomaton I.compactChecker ↔ I.Universal) :=
  ⟨I.compact_unambiguous hu,I.compact_checker_unambiguous,
    (I.universal_iff_compact_equivalent hu).symm⟩

end RegisterAutomata
