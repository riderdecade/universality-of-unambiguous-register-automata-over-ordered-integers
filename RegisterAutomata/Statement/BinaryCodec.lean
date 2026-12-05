import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Nat.Log

/-!
# A binary code for numbers, pairs and lists

A natural number is written as its bit length in unary, a `0`, and then its bits,
lowest first. A list marks each item with a `1` and ends with a `0`. Each codec
carries a proof that reading what was written gives the value back.
-/

namespace RegisterAutomata.BinaryBudget

def width (n : Nat) : Nat := Nat.log 2 n+1

theorem lt_pow_width (n : Nat) : n < 2^width n :=
  Nat.lt_pow_succ_log_self (by decide) n

end RegisterAutomata.BinaryBudget

namespace RegisterAutomata.BinaryCodec

def bitValue (b : Bool) : Nat := if b then 1 else 0
def bitNumber : List Bool → Nat
  | [] => 0
  | b::bs => bitValue b+2*bitNumber bs
def payload : Nat → Nat → List Bool
  | 0,_ => []
  | w+1,n => decide (n%2=1)::payload w (n/2)

theorem payload_length (w n : Nat) : (payload w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [payload,ih]

theorem bitValue_mod (n : Nat) : bitValue (decide (n%2=1)) = n%2 := by
  by_cases h : n%2=1
  · simp [bitValue,h]
  · simp [bitValue,h]
    omega

theorem payload_number (w n : Nat) (h : n < 2^w) : bitNumber (payload w n) = n := by
  induction w generalizing n with
  | zero =>
      simp only [pow_zero] at h
      have hn : n=0 := by omega
      simp [payload,bitNumber,hn]
  | succ w ih =>
      have hd : n/2 < 2^w := by
        rw [pow_succ] at h
        omega
      simp only [payload,bitNumber,bitValue_mod,ih (n/2) hd]
      omega

def readWidth : List Bool → Option (Nat × List Bool)
  | [] => none
  | false::bs => some (0,bs)
  | true::bs => do
      let (w,rest) ← readWidth bs
      return (w+1,rest)

theorem readWidth_prefix (w : Nat) (rest : List Bool) :
    readWidth (List.replicate w true ++ false::rest) = some (w,rest) := by
  induction w with
  | zero => rfl
  | succ w ih => simp [List.replicate_succ,readWidth,ih]

def writeNat (n : Nat) : List Bool :=
  List.replicate (BinaryBudget.width n) true ++ false::payload (BinaryBudget.width n) n
def readNat (bs : List Bool) : Option (Nat × List Bool) := do
  let (w,rest) ← readWidth bs
  if w ≤ rest.length then return (bitNumber (rest.take w),rest.drop w) else none

theorem writeNat_length (n : Nat) : (writeNat n).length = 2*BinaryBudget.width n+1 := by
  simp [writeNat,payload_length]
  omega

theorem readNat_write (n : Nat) (tail : List Bool) :
    readNat (writeNat n ++ tail) = some (n,tail) := by
  unfold readNat writeNat
  rw [List.append_assoc,List.cons_append,readWidth_prefix]
  change (if BinaryBudget.width n ≤ (payload (BinaryBudget.width n) n ++ tail).length
    then some (bitNumber ((payload (BinaryBudget.width n) n ++ tail).take (BinaryBudget.width n)),
      (payload (BinaryBudget.width n) n ++ tail).drop (BinaryBudget.width n)) else none) = some (n,tail)
  have hl : BinaryBudget.width n ≤ (payload (BinaryBudget.width n) n ++ tail).length := by
    simp [payload_length]
  rw [if_pos hl]
  have ht : (payload (BinaryBudget.width n) n ++ tail).take (BinaryBudget.width n) =
      payload (BinaryBudget.width n) n := by
    simpa only [payload_length] using
      (List.take_left : (payload (BinaryBudget.width n) n ++ tail).take
        (payload (BinaryBudget.width n) n).length = payload (BinaryBudget.width n) n)
  have hd : (payload (BinaryBudget.width n) n ++ tail).drop (BinaryBudget.width n) = tail := by
    simpa only [payload_length] using
      (List.drop_left : (payload (BinaryBudget.width n) n ++ tail).drop
        (payload (BinaryBudget.width n) n).length = tail)
  rw [ht,hd]
  rw [payload_number _ _ (BinaryBudget.lt_pow_width n)]

structure Codec (α : Type) where
  write : α → List Bool
  read : List Bool → Option (α × List Bool)
  read_write : ∀ x tail, read (write x ++ tail) = some (x,tail)

def nat : Codec Nat := ⟨writeNat,readNat,readNat_write⟩
def bool : Codec Bool where
  write b := [b]
  read
    | [] => none
    | b::bs => some (b,bs)
  read_write _ _ := rfl

def pair {α β : Type} (a : Codec α) (b : Codec β) : Codec (α × β) where
  write p := a.write p.1 ++ b.write p.2
  read bs := do
    let (x,rest) ← a.read bs
    let (y,tail) ← b.read rest
    return ((x,y),tail)
  read_write p tail := by simp [List.append_assoc,a.read_write,b.read_write]

theorem write_injective {α : Type} (c : Codec α) : Function.Injective c.write := by
  intro x y h
  have hx := c.read_write x []
  have hy := c.read_write y []
  rw [h] at hx
  rw [hy] at hx
  exact (Prod.mk.inj (Option.some.inj hx)).1.symm

def writeList {α : Type} (c : Codec α) : List α → List Bool
  | [] => [false]
  | x::xs => true::(c.write x ++ writeList c xs)

def readList {α : Type} (c : Codec α) : Nat → List Bool → Option (List α × List Bool)
  | 0,_ => none
  | _+1,[] => none
  | _+1,false::bs => some ([],bs)
  | fuel+1,true::bs => do
      let (x,rest) ← c.read bs
      let (xs,tail) ← readList c fuel rest
      return (x::xs,tail)

theorem writeList_length_lower {α : Type} (c : Codec α) (xs : List α) :
    xs.length+1 ≤ (writeList c xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [writeList,List.length_cons,List.length_append] at *; omega

theorem readList_write {α : Type} (c : Codec α) (xs : List α) (tail : List Bool)
    (fuel : Nat) (h : xs.length < fuel) :
    readList c fuel (writeList c xs ++ tail) = some (xs,tail) := by
  induction xs generalizing fuel with
  | nil =>
      cases fuel with
      | zero => simp at h
      | succ fuel => rfl
  | cons x xs ih =>
      cases fuel with
      | zero => simp at h
      | succ fuel =>
          have hn : xs.length < fuel := by simp only [List.length_cons] at h; omega
          simp [writeList,readList,List.append_assoc,c.read_write,ih fuel hn]

def list {α : Type} (c : Codec α) : Codec (List α) where
  write := writeList c
  read bs := readList c bs.length bs
  read_write xs tail := readList_write c xs tail _ (by
    have h := writeList_length_lower c xs
    simp only [List.length_append]
    omega)

end RegisterAutomata.BinaryCodec
