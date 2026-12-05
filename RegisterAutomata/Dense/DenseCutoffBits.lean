import RegisterAutomata.Compact.CompactDimensionBits

/-! Binary-width bounds for the exact Dense.equivalenceBound used by the
compact program. -/
namespace RegisterAutomata.BinaryBudget
open WireAutomaton

def formExponent (k : Nat) : Nat := (2*k+1)+2*((2*k)*k)+(2*k+1)*(2*k+1)
def configExponent (qbits k : Nat) : Nat := qbits+(k+1)*k+formExponent k
def cutoffExponent (n : Nat) : Nat := configExponent (controlExponent n) (2*n+1)+2

theorem nat_le_two_pow (n : Nat) : n ≤ 2^n := (Nat.lt_pow_self (by decide)).le

theorem formBound_power (k : Nat) : OrderedAtoms.formBound k ≤ 2^formExponent k := by
  have h1 := nat_le_two_pow (2*k+1)
  have h2 : 3^((2*k)*k) ≤ 2^(2*((2*k)*k)) := by
    simpa only [pow_mul] using Nat.pow_le_pow_left (show 3 ≤ (2 : Nat)^2 by decide) ((2*k)*k)
  have h3 : (2*k+1).factorial ≤ 2^((2*k+1)*(2*k+1)) := by
    apply (Nat.factorial_le_pow _).trans
    simpa only [pow_mul] using Nat.pow_le_pow_left h1 (2*k+1)
  have h := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  simpa only [OrderedAtoms.formBound,formExponent,pow_add] using h

theorem configBound_power {q qbits : Nat} (k : Nat) (hq : q ≤ 2^qbits) :
    OrderedAtoms.configBound q k ≤ 2^configExponent qbits k := by
  have hk : (k+1)^k ≤ 2^((k+1)*k) := by
    simpa only [pow_mul] using Nat.pow_le_pow_left (nat_le_two_pow (k+1)) k
  have h := Nat.mul_le_mul (Nat.mul_le_mul hq hk) (formBound_power k)
  simpa only [OrderedAtoms.configBound,configExponent,pow_add] using h

theorem configExponent_mono (qbits : Nat) {k K : Nat} (hk : k ≤ K) :
    configExponent qbits k ≤ configExponent qbits K := by
  have hsq := Nat.mul_le_mul hk hk
  unfold configExponent formExponent
  nlinarith

theorem equivalenceBound_power {q₁ q₂ k₁ k₂ qbits K : Nat}
    (hq₁ : q₁ ≤ 2^qbits) (hq₂ : q₂ ≤ 2^qbits) (hk₁ : k₁ ≤ K) (hk₂ : k₂ ≤ K) :
    Dense.equivalenceBound q₁ k₁ q₂ k₂ < 2^(configExponent qbits K+2) := by
  have h1 := (configBound_power k₁ hq₁).trans
    (Nat.pow_le_pow_right (by decide) (configExponent_mono qbits hk₁))
  have h2 := (configBound_power k₂ hq₂).trans
    (Nat.pow_le_pow_right (by decide) (configExponent_mono qbits hk₂))
  have hp : 0 < 2^configExponent qbits K := by positivity
  unfold Dense.equivalenceBound
  rw [pow_add]
  norm_num
  omega

theorem compact_cutoff_width (p : IntegerWire) (h : registerPrecheck p.2.2 = true) :
    width (Dense.equivalenceBound (controlDimension p) (p.2.2.1.2.1+1) 2 1) ≤
      cutoffExponent (inputBudget p) := by
  have hq := (controlDimension_bound p h).le
  have hq2 : 2 ≤ 2^controlExponent (inputBudget p) := by
    calc
      2 = 2^1 := by decide
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold controlExponent; omega)
  have hk := Nat.add_le_add_right (precheck_register_bound p h) 1
  exact width_le_of_lt_pow (by unfold cutoffExponent; omega)
    (equivalenceBound_power hq hq2 hk (by omega))

theorem integer_compact_cutoff_width (I : IntegerInput)
    (h : registerPrecheck (encodeSource I.automaton) = true) :
    width (Dense.equivalenceBound (I.controlSize*(I.coreSize+2)^I.registerCount+1)
      (I.registerCount+1) 2 1) ≤ cutoffExponent (inputBudget (integerWire I)) := by
  have hb := compact_cutoff_width (integerWire I) h
  rw [controlDimension_spec] at hb
  exact hb

end RegisterAutomata.BinaryBudget
