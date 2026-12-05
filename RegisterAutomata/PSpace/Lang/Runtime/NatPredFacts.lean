import RegisterAutomata.PSpace.Lang.Runtime.NatSuccFacts

namespace RegisterAutomata.PSpace.Lang.Runtime

open RegisterAutomata

/-- Binary borrow on a least-significant-bit-first payload. -/
def borrowPayload : Bool → List Bool → Bool × List Bool
  | false, bits => (false, bits)
  | true, [] => (true, [])
  | true, false :: bits =>
      let out := borrowPayload true bits
      (out.1, true :: out.2)
  | true, true :: bits => (false, false :: bits)

@[simp] theorem borrowPayload_false (bits : List Bool) :
    borrowPayload false bits = (false, bits) := by
  cases bits <;> rfl

theorem borrowPayload_append (borrow : Bool) (left right : List Bool) :
    borrowPayload borrow (left ++ right) =
      let first := borrowPayload borrow left
      let second := borrowPayload first.1 right
      (second.1, first.2 ++ second.2) := by
  induction left generalizing borrow with
  | nil => cases borrow <;> simp [borrowPayload]
  | cons bit left ih =>
      cases borrow <;> cases bit <;>
        simp [borrowPayload, ih]

theorem borrowPayload_length (borrow : Bool) (bits : List Bool) :
    (borrowPayload borrow bits).2.length = bits.length := by
  induction bits generalizing borrow with
  | nil => cases borrow <;> rfl
  | cons bit bits ih =>
      cases borrow <;> cases bit <;>
        simp [borrowPayload, ih]

/-- Borrow is the finite-token inverse of carry. On carry overflow there is
one extra high zero; this is exactly the bit removed by canonical shrinking. -/
theorem borrowPayload_carryPayload (bits : List Bool) :
    let carried := carryPayload true bits
    borrowPayload true
        (carried.2 ++ if carried.1 then [true] else []) =
      (false, bits ++ if carried.1 then [false] else []) := by
  induction bits with
  | nil => simp [carryPayload, borrowPayload]
  | cons bit bits ih =>
      cases bit
      · simp [carryPayload, borrowPayload]
      · cases hc : (carryPayload true bits).1 <;>
          simp [carryPayload, borrowPayload, hc] at ih ⊢ <;>
          simp [ih]

/-- The successor canonicalization theorem, turned around: scanning the
canonical payload of `m+1` by finite borrow reconstructs the canonical payload
of `m`, with precisely one removable high zero iff carry overflowed. -/
theorem borrowPayload_canonical_pred (m : Nat) :
    let width := BinaryBudget.width m
    let carried := carryPayload true (BinaryCodec.payload width m)
    let input := carried.2 ++ if carried.1 then [true] else []
    BinaryBudget.width (m + 1) =
        (if carried.1 then width + 1 else width) ∧
      input = BinaryCodec.payload (BinaryBudget.width (m + 1)) (m + 1) ∧
      borrowPayload true input =
        (false, BinaryCodec.payload width m ++
          if carried.1 then [false] else []) := by
  dsimp
  let width := BinaryBudget.width m
  let carried := carryPayload true (BinaryCodec.payload width m)
  have hs := carryPayload_canonical_succ m
  have hi := borrowPayload_carryPayload (BinaryCodec.payload width m)
  change BinaryBudget.width (m + 1) =
        (if carried.1 then width + 1 else width) ∧
      carried.2 ++ (if carried.1 then [true] else []) =
        BinaryCodec.payload (BinaryBudget.width (m + 1)) (m + 1) ∧
      borrowPayload true
          (carried.2 ++ (if carried.1 then [true] else [])) =
        (false, BinaryCodec.payload width m ++
          if carried.1 then [false] else [])
  cases hc : carried.1 with
  | false =>
      change (carryPayload true (BinaryCodec.payload width m)).1 = false at hc
      exact ⟨by simpa [width, hc] using hs.1,
        by simpa [width, carried, hc] using hs.2,
        by simpa [width, carried, hc] using hi⟩
  | true =>
      change (carryPayload true (BinaryCodec.payload width m)).1 = true at hc
      exact ⟨by simpa [width, hc] using hs.1,
        by simpa [width, carried, hc] using hs.2,
        by simpa [width, carried, hc] using hi⟩

theorem borrowPayload_canonical_front (m : Nat) (positive : 0 < m) :
    ∃ d front,
      BinaryBudget.width (m + 1) = d + 2 ∧
      BinaryCodec.payload (BinaryBudget.width (m + 1)) (m + 1) =
        front ++ [true] ∧
      front.length = d + 1 ∧
      let middle := borrowPayload true front
      BinaryBudget.width m = (if middle.1 then d + 1 else d + 2) ∧
      (if middle.1 then middle.2 else middle.2 ++ [true]) =
        BinaryCodec.payload (BinaryBudget.width m) m := by
  have hw2 : 2 ≤ BinaryBudget.width (m + 1) :=
    width_at_least_two (by omega)
  obtain ⟨d, hd⟩ : ∃ d, BinaryBudget.width (m + 1) = d + 2 :=
    ⟨BinaryBudget.width (m + 1) - 2, by omega⟩
  obtain ⟨front, hinput⟩ :=
    canonical_payload_eq_front_true (n := m + 1) (by omega)
  have hfront : front.length = d + 1 := by
    have hlen := BinaryCodec.payload_length
      (BinaryBudget.width (m + 1)) (m + 1)
    rw [hinput, List.length_append] at hlen
    simp only [List.length_cons, List.length_nil, zero_add] at hlen
    omega
  let middle := borrowPayload true front
  let width := BinaryBudget.width m
  let carried := carryPayload true (BinaryCodec.payload width m)
  have hcanon := borrowPayload_canonical_pred m
  change BinaryBudget.width (m + 1) =
        (if carried.1 then width + 1 else width) ∧
      carried.2 ++ (if carried.1 then [true] else []) =
        BinaryCodec.payload (BinaryBudget.width (m + 1)) (m + 1) ∧
      borrowPayload true
          (carried.2 ++ (if carried.1 then [true] else [])) =
        (false, BinaryCodec.payload width m ++
          if carried.1 then [false] else []) at hcanon
  have hborrow : borrowPayload true (front ++ [true]) =
      (false, middle.2 ++ [if middle.1 then false else true]) := by
    rw [borrowPayload_append]
    cases hm : middle.1 <;> simp [middle, hm, borrowPayload]
  obtain ⟨base, hbase⟩ := canonical_payload_eq_front_true positive
  have hraw : middle.2 ++ [if middle.1 then false else true] =
      BinaryCodec.payload width m ++ if carried.1 then [false] else [] := by
    have hb := hcanon.2.2
    rw [hcanon.2.1, hinput, hborrow] at hb
    simpa using congrArg Prod.snd hb
  refine ⟨d, front, hd, hinput, hfront, ?_⟩
  dsimp only
  cases hm : middle.1 with
  | false =>
      cases hc : carried.1 with
      | false =>
          have hw := hcanon.1
          have hp := hraw
          simp [hm, hc] at hw hp ⊢
          exact ⟨by omega, by simpa [width] using hp⟩
      | true =>
          have hp := hraw
          rw [hbase] at hp
          have hlast := congrArg List.getLast? hp
          simp [hm, hc] at hlast
  | true =>
      cases hc : carried.1 with
      | false =>
          have hp := hraw
          rw [hbase] at hp
          have hlast := congrArg List.getLast? hp
          simp [hm, hc] at hlast
      | true =>
          have hw := hcanon.1
          have hp := hraw
          simp [hm, hc] at hw hp ⊢
          exact ⟨by omega, by simpa [width] using hp⟩

end RegisterAutomata.PSpace.Lang.Runtime
