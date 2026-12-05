import RegisterAutomata.Encoding.BinaryBudget

/-! Polynomial bounds on the binary widths of the compact dimensions, measured
by `BinaryBudget.inputBudget`. -/
namespace RegisterAutomata.BinaryBudget
open WireAutomaton

def controlDimension (p : IntegerWire) : Nat :=
  p.2.2.1.1*(2*coreRadius p.1+3)^p.2.2.1.2.1+1
def alphabetDimension (p : IntegerWire) : Nat := p.2.1*(2*coreRadius p.1+3)+1
def controlExponent (n : Nat) : Nat := (n+2)*(2*n+1)+2
def alphabetExponent (n : Nat) : Nat := 2*(n+2)+2

theorem product_power_bound {q b n : Nat} (k : Nat)
    (hq : q ≤ 2^n) (hb : b ≤ 2^n) : q*b^k ≤ 2^(n*(k+1)) := by
  calc
    _ ≤ 2^n*(2^n)^k := Nat.mul_le_mul hq (Nat.pow_le_pow_left hb k)
    _ = _ := by rw [← pow_mul,← pow_add]; congr 1; ring

theorem add_one_lt_pow_add_two {v e : Nat} (h : v ≤ 2^e) : v+1 < 2^(e+2) := by
  have hp : 0 < 2^e := by positivity
  rw [pow_add]
  norm_num
  omega

theorem controlDimension_bound (p : IntegerWire) (h : registerPrecheck p.2.2 = true) :
    controlDimension p < 2^controlExponent (inputBudget p) := by
  have hk := precheck_register_bound p h
  have hv := product_power_bound p.2.2.1.2.1 (source_control_bound p).le (core_base_bound p).le
  have he : (inputBudget p+2)*(p.2.2.1.2.1+1) ≤
      (inputBudget p+2)*(2*inputBudget p+1) := Nat.mul_le_mul_left _ (by omega)
  exact add_one_lt_pow_add_two (hv.trans (Nat.pow_le_pow_right (by decide) he))

theorem alphabetDimension_bound (p : IntegerWire) :
    alphabetDimension p < 2^alphabetExponent (inputBudget p) := by
  have hv := product_power_bound 1 (source_alphabet_bound p).le (core_base_bound p).le
  have he : (inputBudget p+2)*(1+1) = 2*(inputBudget p+2) := by ring
  simp only [pow_one,he] at hv
  exact add_one_lt_pow_add_two hv

theorem compact_dimension_widths (p : IntegerWire) (h : registerPrecheck p.2.2 = true) :
    width (controlDimension p) ≤ controlExponent (inputBudget p) ∧
    width (alphabetDimension p) ≤ alphabetExponent (inputBudget p) ∧
    p.2.2.1.2.1+1 ≤ 2*inputBudget p+1 := by
  exact ⟨width_le_of_lt_pow (by unfold controlExponent; omega) (controlDimension_bound p h),
    width_le_of_lt_pow (by unfold alphabetExponent; omega) (alphabetDimension_bound p),
    Nat.add_le_add_right (precheck_register_bound p h) 1⟩

theorem controlDimension_spec (I : IntegerInput) :
    controlDimension (integerWire I) = I.controlSize*(I.coreSize+2)^I.registerCount+1 := by
  unfold controlDimension integerWire
  rw [coreRadius_spec]
  simp [encodeSource,IntegerInput.coreSize,Nat.add_assoc]

theorem alphabetDimension_spec (I : IntegerInput) :
    alphabetDimension (integerWire I) = I.alphabetSize*(I.coreSize+2)+1 := by
  unfold alphabetDimension integerWire
  rw [coreRadius_spec]
  simp [IntegerInput.coreSize,Nat.add_assoc]

theorem universal_compact_dimension_widths (I : IntegerInput)
    (hu : I.Unambiguous) (hU : I.Universal) :
    width (I.controlSize*(I.coreSize+2)^I.registerCount+1) ≤
      controlExponent (inputBudget (integerWire I)) ∧
    width (I.alphabetSize*(I.coreSize+2)+1) ≤
      alphabetExponent (inputBudget (integerWire I)) ∧
    I.registerCount+1 ≤ 2*inputBudget (integerWire I)+1 := by
  have h := compact_dimension_widths (integerWire I) (universal_registerPrecheck I hu hU)
  rw [controlDimension_spec,alphabetDimension_spec] at h
  exact h

end RegisterAutomata.BinaryBudget
