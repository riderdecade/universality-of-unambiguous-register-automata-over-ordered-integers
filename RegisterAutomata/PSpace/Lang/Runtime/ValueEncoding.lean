import RegisterAutomata.PSpace.Lang.BigStep
import RegisterAutomata.Encoding.BinaryCodec

namespace RegisterAutomata.PSpace.Lang.Runtime

inductive VTok
  | natOpen
  | listOpen
  | bit (value : Bool)
  | close
  deriving DecidableEq, Fintype, Repr

def encodeNatPayload (n : ℕ) : List VTok :=
  (BinaryCodec.writeNat n).map VTok.bit

def encodeV : V → List VTok
  | .nat n => .natOpen :: (encodeNatPayload n ++ [.close])
  | .list xs => .listOpen :: (xs.flatMap encodeV ++ [.close])
termination_by v => v

def encodedValuesSize (xs : List V) : ℕ :=
  (xs.map fun v => (encodeV v).length).sum

mutual

def decodeCostV : V → ℕ
  | .nat _ => 1
  | .list xs => decodeCostList xs + 1

def decodeCostList : List V → ℕ
  | [] => 1
  | v :: vs => max (decodeCostV v) (decodeCostList vs) + 1

end

def decodeNatPayload : List VTok → Option (List Bool × List VTok)
  | .close :: tail => some ([], tail)
  | .bit b :: tokens => do
      let (bs, tail) ← decodeNatPayload tokens
      return (b :: bs, tail)
  | _ => none

abbrev DecodeResult := Sum (V × List VTok) (List V × List VTok)

def decodeFuel : ℕ → Bool → List VTok → Option DecodeResult
  | 0, _, _ => none
  | _ + 1, false, .natOpen :: tokens => do
      let (bs, tail) ← decodeNatPayload tokens
      let (n, rest) ← BinaryCodec.readNat bs
      if rest.isEmpty then return .inl (.nat n, tail) else none
  | fuel + 1, false, .listOpen :: tokens => do
      match ← decodeFuel fuel true tokens with
      | .inr (xs, tail) => return .inl (.list xs, tail)
      | _ => none
  | _ + 1, false, _ => none
  | _ + 1, true, .close :: tail => some (.inr ([], tail))
  | fuel + 1, true, tokens => do
      match ← decodeFuel fuel false tokens with
      | .inl (v, rest) =>
          match ← decodeFuel fuel true rest with
          | .inr (vs, tail) => return .inr (v :: vs, tail)
          | _ => none
      | _ => none

def decodeVFuel (fuel : ℕ) (tokens : List VTok) : Option (V × List VTok) := do
  match ← decodeFuel fuel false tokens with
  | .inl result => return result
  | _ => none

def decodeListFuel (fuel : ℕ) (tokens : List VTok) : Option (List V × List VTok) := do
  match ← decodeFuel fuel true tokens with
  | .inr result => return result
  | _ => none

def decodeV (tokens : List VTok) : Option (V × List VTok) :=
  decodeVFuel (tokens.length + 1) tokens

@[simp] theorem encodeNatPayload_length (n : ℕ) :
    (encodeNatPayload n).length = 2 * BinaryBudget.width n + 1 := by
  simp [encodeNatPayload, BinaryCodec.writeNat_length]

@[simp] theorem encodeV_nat_length (n : ℕ) :
    (encodeV (.nat n)).length = 2 * BinaryBudget.width n + 3 := by
  simp [encodeV]

@[simp] theorem encodeV_list_length (xs : List V) :
    (encodeV (.list xs)).length = encodedValuesSize xs + 2 := by
  simp [encodeV, encodedValuesSize, List.length_flatMap]

theorem encodeV_ne_nil (v : V) : encodeV v ≠ [] := by
  cases v <;> simp [encodeV]

theorem encodeV_length_pos (v : V) : 0 < (encodeV v).length :=
  by cases v <;> simp [encodeV]

@[simp] theorem encodeV_bitsV (x : List Bool) :
    encodeV (bitsV x) =
      .listOpen ::
        ((x.map fun b => VTok.natOpen ::
          ((BinaryCodec.writeNat (if b then 1 else 0)).map VTok.bit ++ [.close])).flatten ++
          [.close]) := by
  unfold bitsV
  simp only [encodeV]
  congr 2
  induction x with
  | nil => rfl
  | cons b x ih => simp [encodeV, encodeNatPayload, ih]

theorem encodedValuesSize_append (xs ys : List V) :
    encodedValuesSize (xs ++ ys) = encodedValuesSize xs + encodedValuesSize ys := by
  simp [encodedValuesSize, List.map_append, List.sum_append]

theorem decodeNatPayload_bits (bs : List Bool) (tail : List VTok) :
    decodeNatPayload (bs.map VTok.bit ++ .close :: tail) = some (bs, tail) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [decodeNatPayload, ih]

theorem decodeNatPayload_encode (n : ℕ) (tail : List VTok) :
    decodeNatPayload (encodeNatPayload n ++ .close :: tail) =
      some (BinaryCodec.writeNat n, tail) := by
  simpa [encodeNatPayload] using decodeNatPayload_bits (BinaryCodec.writeNat n) tail

theorem decodeFuel_values_cons_step (fuel : ℕ) (v : V) (rest : List VTok) :
    decodeFuel (fuel + 1) true (encodeV v ++ rest) =
      (do
        match ← decodeFuel fuel false (encodeV v ++ rest) with
        | .inl (value, suffix) =>
            match ← decodeFuel fuel true suffix with
            | .inr (values, tail) => return .inr (value :: values, tail)
            | _ => none
        | _ => none) := by
  cases v <;> simp [encodeV, decodeFuel]

theorem decodeFuel_encode : ∀ fuel : ℕ,
    (∀ (v : V) (tail : List VTok), decodeCostV v ≤ fuel →
      decodeFuel fuel false (encodeV v ++ tail) = some (.inl (v, tail))) ∧
    (∀ (xs : List V) (tail : List VTok), decodeCostList xs ≤ fuel →
      decodeFuel fuel true (xs.flatMap encodeV ++ .close :: tail) = some (.inr (xs, tail)))
  | 0 => by
      constructor
      · intro v tail h
        cases v <;> simp [decodeCostV] at h
      · intro xs tail h
        cases xs <;> simp [decodeCostList] at h
  | fuel + 1 => by
      have ih := decodeFuel_encode fuel
      constructor
      · intro v tail h
        cases v with
        | nat n =>
            have hr : BinaryCodec.readNat (BinaryCodec.writeNat n) = some (n, []) := by
              simpa using BinaryCodec.readNat_write n []
            simp only [encodeV, List.cons_append, decodeFuel]
            rw [show (encodeNatPayload n ++ [.close]) ++ tail =
                encodeNatPayload n ++ .close :: tail by simp]
            rw [decodeNatPayload_encode n tail]
            simp [hr]
        | list xs =>
            have hxs : decodeCostList xs ≤ fuel := by
              simp only [decodeCostV] at h
              omega
            simp [encodeV, decodeFuel, ih.2 xs tail hxs]
      · intro xs tail h
        cases xs with
        | nil => rfl
        | cons v vs =>
            have hv : decodeCostV v ≤ fuel := by
              simp only [decodeCostList] at h
              omega
            have hvs : decodeCostList vs ≤ fuel := by
              simp only [decodeCostList] at h
              omega
            simp only [List.flatMap_cons, List.append_assoc]
            rw [decodeFuel_values_cons_step]
            rw [ih.1 v (vs.flatMap encodeV ++ .close :: tail) hv]
            simp [ih.2 vs tail hvs]
termination_by fuel => fuel

theorem decodeVFuel_encode (fuel : ℕ) (v : V) (tail : List VTok)
    (h : decodeCostV v ≤ fuel) :
    decodeVFuel fuel (encodeV v ++ tail) = some (v, tail) :=
  by simp [decodeVFuel, (decodeFuel_encode fuel).1 v tail h]

theorem decodeListFuel_encode (fuel : ℕ) (xs : List V) (tail : List VTok)
    (h : decodeCostList xs ≤ fuel) :
    decodeListFuel fuel (xs.flatMap encodeV ++ .close :: tail) = some (xs, tail) :=
  by simp [decodeListFuel, (decodeFuel_encode fuel).2 xs tail h]

mutual

theorem decodeCostV_le_encodeV_length (v : V) :
    decodeCostV v ≤ (encodeV v).length := by
  cases v with
  | nat n => simp [decodeCostV]
  | list xs =>
      have ih := decodeCostList_le_flatMap_length xs
      simp only [decodeCostV, encodeV_list_length, encodedValuesSize]
      simpa [List.length_flatMap] using Nat.add_le_add_right ih 1
termination_by structural v

theorem decodeCostList_le_flatMap_length (xs : List V) :
    decodeCostList xs ≤ (xs.flatMap encodeV).length + 1 := by
  cases xs with
  | nil => simp [decodeCostList]
  | cons v vs =>
      have ihv := decodeCostV_le_encodeV_length v
      have ihvs := decodeCostList_le_flatMap_length vs
      have hp := encodeV_length_pos v
      simp only [decodeCostList, List.flatMap_cons, List.length_append]
      omega
termination_by structural xs

end

@[simp] theorem decodeV_encode (v : V) (tail : List VTok) :
    decodeV (encodeV v ++ tail) = some (v, tail) := by
  unfold decodeV
  apply decodeVFuel_encode
  have h := decodeCostV_le_encodeV_length v
  simp only [List.length_append]
  omega

theorem encodeV_injective : Function.Injective encodeV := by
  intro v w h
  have hv := decodeV_encode v []
  have hw := decodeV_encode w []
  rw [h] at hv
  rw [hw] at hv
  exact (Prod.mk.inj (Option.some.inj hv)).1.symm

end RegisterAutomata.PSpace.Lang.Runtime
