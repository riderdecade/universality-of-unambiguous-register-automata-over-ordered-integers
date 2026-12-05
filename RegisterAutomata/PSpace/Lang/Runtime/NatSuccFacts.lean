import RegisterAutomata.PSpace.Lang.Runtime.NatPayloadFacts

namespace RegisterAutomata.PSpace.Lang.Runtime

open RegisterAutomata

/-- Binary carry on a least-significant-bit-first payload. -/
def carryPayload : Bool → List Bool → Bool × List Bool
  | false, bits => (false, bits)
  | true, [] => (true, [])
  | true, false :: bits => (false, true :: bits)
  | true, true :: bits =>
      let out := carryPayload true bits
      (out.1, false :: out.2)

@[simp] theorem carryPayload_false (bits : List Bool) :
    carryPayload false bits = (false, bits) := by
  cases bits <;> rfl

theorem carryPayload_append (carry : Bool) (left right : List Bool) :
    carryPayload carry (left ++ right) =
      let first := carryPayload carry left
      let second := carryPayload first.1 right
      (second.1, first.2 ++ second.2) := by
  induction left generalizing carry with
  | nil => cases carry <;> simp [carryPayload]
  | cons bit left ih =>
      cases carry <;> cases bit <;>
        simp [carryPayload, ih]

theorem carryPayload_length (carry : Bool) (bits : List Bool) :
    (carryPayload carry bits).2.length = bits.length := by
  induction bits generalizing carry with
  | nil => cases carry <;> rfl
  | cons bit bits ih =>
      cases carry <;> cases bit <;>
        simp [carryPayload, ih]

private theorem bitNumber_lt_pow_length (bits : List Bool) :
    BinaryCodec.bitNumber bits < 2 ^ bits.length := by
  induction bits with
  | nil => simp [BinaryCodec.bitNumber]
  | cons bit bits ih =>
      cases bit <;>
        simp [BinaryCodec.bitNumber, BinaryCodec.bitValue, pow_succ] at * <;>
        omega

theorem carryPayload_number (carry : Bool) (bits : List Bool) :
    BinaryCodec.bitNumber (carryPayload carry bits).2 +
        (if (carryPayload carry bits).1 then 2 ^ bits.length else 0) =
      BinaryCodec.bitNumber bits + (if carry then 1 else 0) := by
  induction bits generalizing carry with
  | nil => cases carry <;> simp [carryPayload, BinaryCodec.bitNumber]
  | cons bit bits ih =>
      cases carry <;> cases bit
      · simp [carryPayload]
      · simp [carryPayload]
      · simp [carryPayload, BinaryCodec.bitNumber, BinaryCodec.bitValue]
        omega
      · have h := ih true
        cases hc : (carryPayload true bits).1 <;>
          simp [carryPayload, BinaryCodec.bitNumber, BinaryCodec.bitValue,
            hc, pow_succ] at h ⊢ <;> omega

private theorem bitNumber_append_true (bits : List Bool) :
    BinaryCodec.bitNumber (bits ++ [true]) =
      BinaryCodec.bitNumber bits + 2 ^ bits.length := by
  induction bits with
  | nil => simp [BinaryCodec.bitNumber, BinaryCodec.bitValue]
  | cons bit bits ih =>
      cases bit <;>
        simp [BinaryCodec.bitNumber, BinaryCodec.bitValue, ih, pow_succ] <;>
        omega

private theorem bitNumber_injective_of_length {left right : List Bool}
    (hlen : left.length = right.length)
    (hnum : BinaryCodec.bitNumber left = BinaryCodec.bitNumber right) :
    left = right := by
  induction left generalizing right with
  | nil =>
      have hr : right = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
      simp [hr]
  | cons bit bits ih =>
      cases right with
      | nil => simp at hlen
      | cons other rest =>
          have htailLen : bits.length = rest.length := by simpa using hlen
          have hparity : BinaryCodec.bitValue bit = BinaryCodec.bitValue other := by
            have hmod := congrArg (fun n => n % 2) hnum
            cases bit <;> cases other <;>
              simp [BinaryCodec.bitNumber, BinaryCodec.bitValue] at hmod ⊢
          have hbit : bit = other := by
            cases bit <;> cases other <;>
              simp [BinaryCodec.bitValue] at hparity ⊢
          subst other
          have htail : BinaryCodec.bitNumber bits = BinaryCodec.bitNumber rest := by
            cases bit <;>
              simp [BinaryCodec.bitNumber, BinaryCodec.bitValue] at hnum <;>
              omega
          rw [ih htailLen htail]

private theorem canonical_width_lower (n : Nat) :
    2 ^ (BinaryBudget.width n - 1) ≤ n + 1 := by
  by_cases hn : n = 0
  · subst n
    simp [BinaryBudget.width]
  · have hpow := Nat.pow_log_le_self 2 hn
    simpa [BinaryBudget.width] using hpow.trans (Nat.le_succ n)

/-- The payload produced by finite carry, with a new high bit on overflow,
is exactly the canonical payload of the successor. -/
theorem carryPayload_canonical_succ (n : Nat) :
    let width := BinaryBudget.width n
    let carried := carryPayload true (BinaryCodec.payload width n)
    let output := if carried.1 then carried.2 ++ [true] else carried.2
    BinaryBudget.width (n + 1) = (if carried.1 then width + 1 else width) ∧
      output = BinaryCodec.payload (BinaryBudget.width (n + 1)) (n + 1) := by
  dsimp
  let w := BinaryBudget.width n
  let bits := BinaryCodec.payload w n
  let carried := carryPayload true bits
  change BinaryBudget.width (n + 1) =
      (if carried.1 then w + 1 else w) ∧
    (if carried.1 then carried.2 ++ [true] else carried.2) =
      BinaryCodec.payload (BinaryBudget.width (n + 1)) (n + 1)
  have hwpos : 0 < w := by simp [w, BinaryBudget.width]
  have hbitsLen : bits.length = w := by simp [bits, BinaryCodec.payload_length]
  have hnlt : n < 2 ^ w := by simpa [w] using BinaryBudget.lt_pow_width n
  have hbitsNum : BinaryCodec.bitNumber bits = n := by
    exact BinaryCodec.payload_number w n hnlt
  have hcarry := carryPayload_number true bits
  have houtLen : carried.2.length = w := by
    simpa [carried, hbitsLen] using carryPayload_length true bits
  by_cases hc : carried.1 = true
  · have hnle : n + 1 ≤ 2 ^ w := by omega
    have hsum : BinaryCodec.bitNumber carried.2 + 2 ^ w = n + 1 := by
      simpa [carried, bits, hc, hbitsLen, hbitsNum] using hcarry
    have hnEq : n + 1 = 2 ^ w := by omega
    have hwidth : BinaryBudget.width (n + 1) = w + 1 := by
      unfold BinaryBudget.width
      rw [hnEq, Nat.log_pow (by omega : 1 < 2)]
    have houtNum :
        BinaryCodec.bitNumber (carried.2 ++ [true]) = n + 1 := by
      rw [bitNumber_append_true, houtLen]
      omega
    have houtLength : (carried.2 ++ [true]).length = w + 1 := by
      simp [houtLen]
    have hpayloadNum := BinaryCodec.payload_number (w + 1) (n + 1) (by
      rw [hnEq, pow_succ]
      omega)
    have hpayloadLen := BinaryCodec.payload_length (w + 1) (n + 1)
    constructor
    · simp [hc, hwidth]
    · simp only [hc, if_true, hwidth]
      exact bitNumber_injective_of_length
        (by simpa [houtLength] using hpayloadLen.symm)
        (houtNum.trans hpayloadNum.symm)
  · have hcfalse : carried.1 = false := by
      cases hbool : carried.1 with
      | false => rfl
      | true => exact (hc hbool).elim
    have houtNum : BinaryCodec.bitNumber carried.2 = n + 1 := by
      simpa [carried, bits, hcfalse, hbitsLen, hbitsNum] using hcarry
    have hupper : n + 1 < 2 ^ w := by
      have hbound := bitNumber_lt_pow_length carried.2
      simpa [houtLen, houtNum] using hbound
    have hlower : 2 ^ (w - 1) ≤ n + 1 := by
      simpa [w] using canonical_width_lower n
    have hupper' : n + 1 < 2 ^ ((w - 1) + 1) := by
      have hexp : (w - 1) + 1 = w := by omega
      simpa [hexp] using hupper
    have hlog : Nat.log 2 (n + 1) = w - 1 :=
      Nat.log_eq_of_pow_le_of_lt_pow hlower hupper'
    have hwidth : BinaryBudget.width (n + 1) = w := by
      unfold BinaryBudget.width
      omega
    have hpayloadNum := BinaryCodec.payload_number w (n + 1) hupper
    have hpayloadLen := BinaryCodec.payload_length w (n + 1)
    constructor
    · simp [hcfalse, hwidth]
    · simp only [hcfalse, hwidth]
      exact bitNumber_injective_of_length
        (by simpa [houtLen] using hpayloadLen.symm)
        (houtNum.trans hpayloadNum.symm)

end RegisterAutomata.PSpace.Lang.Runtime
