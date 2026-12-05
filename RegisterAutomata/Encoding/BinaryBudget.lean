import RegisterAutomata.Statement.BinaryCodec
import RegisterAutomata.Encoding.RegisterPrecheck
import Mathlib.Data.Nat.Log

/-! Explicit numeric size measure: original guard-token count, binary widths
of state/alphabet counts, and signed constant widths. -/
namespace RegisterAutomata.BinaryBudget
open WireAutomaton

def constantBudget (cs : List SignedConstant) : Nat :=
  (cs.map fun c => width c.2+1).sum
def inputBudget (p : IntegerWire) : Nat :=
  1+tableBudget p.2.2.2.2+width p.2.2.1.1+width p.2.1+constantBudget p.1

theorem width_le_of_lt_pow {n e : Nat} (he : 0 < e) (h : n < 2^e) :
    width n ≤ e := by
  have hl := Nat.log_lt_of_lt_pow' (Nat.ne_of_gt he) h
  exact hl

theorem radius_bound (cs : List SignedConstant) :
    coreRadius cs+1 ≤ 2^constantBudget cs := by
  induction cs with
  | nil => simp [coreRadius,constantBudget]
  | cons c cs ih =>
    have hc : c.2+1 ≤ 2^(width c.2+1) := by
      have h := lt_pow_width c.2
      have hm : 2^width c.2 ≤ 2^(width c.2+1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hm := Nat.mul_le_mul hc ih
    have hp : c.2+coreRadius cs+1 ≤ (c.2+1)*(coreRadius cs+1) := by nlinarith
    calc
      _ ≤ (c.2+1)*(coreRadius cs+1) := by simpa [coreRadius] using hp
      _ ≤ 2^(width c.2+1)*2^constantBudget cs := hm
      _ = _ := by simp [constantBudget,pow_add]

theorem inputBudget_positive (p : IntegerWire) : 0 < inputBudget p := by
  unfold inputBudget
  omega

theorem core_base_bound (p : IntegerWire) :
    2*coreRadius p.1+3 < 2^(inputBudget p+2) := by
  have hr := radius_bound p.1
  have hz : 0 < 2^constantBudget p.1 := by positivity
  have hn : constantBudget p.1+2 ≤ inputBudget p+2 := by unfold inputBudget; omega
  have hs : 2*coreRadius p.1+3 < 2^(constantBudget p.1+2) := by
    rw [pow_add]
    norm_num
    nlinarith
  exact hs.trans_le (Nat.pow_le_pow_right (by decide) hn)

theorem source_control_bound (p : IntegerWire) : p.2.2.1.1 < 2^(inputBudget p+2) := by
  apply (lt_pow_width _).trans_le
  apply Nat.pow_le_pow_right (by decide)
  unfold inputBudget
  omega

theorem source_alphabet_bound (p : IntegerWire) : p.2.1 < 2^(inputBudget p+2) := by
  apply (lt_pow_width _).trans_le
  apply Nat.pow_le_pow_right (by decide)
  unfold inputBudget
  omega

theorem precheck_register_bound (p : IntegerWire) (h : registerPrecheck p.2.2 = true) :
    p.2.2.1.2.1 ≤ 2*inputBudget p := by
  have hk : p.2.2.1.2.1 ≤ 2*tableBudget p.2.2.2.2 := of_decide_eq_true h
  unfold inputBudget
  omega

end RegisterAutomata.BinaryBudget
