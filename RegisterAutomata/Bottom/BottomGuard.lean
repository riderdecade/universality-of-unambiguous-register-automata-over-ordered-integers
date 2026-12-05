import RegisterAutomata.Model.Lemmas

/-! Bottom-aware relational guards translated to integer payloads and finite masks. -/
namespace RegisterAutomata.BottomInteger

abbrev Value := Option Int
abbrev Mask (k : Nat) := Fin k → Bool

/-- Bottom is incomparable, including with itself. This is not Option's order. -/
abbrev valueLT : LT Value where
  lt x y := match x, y with
    | some a, some b => a < b
    | _, _ => False

attribute [local instance] valueLT

def encodeMask {k : Nat} (v : Fin k → Value) : Mask k := fun i => (v i).isNone
def encodePayload {k : Nat} (v : Fin k → Value) : Fin k → Int := fun i => (v i).getD 0
def encode {k : Nat} (v : Fin k → Value) := (encodeMask v, encodePayload v)
def decode {k : Nat} (m : Mask k) (x : Fin k → Int) : Fin k → Value :=
  fun i => if m i then none else some (x i)
def Canonical {k : Nat} (m : Mask k) (x : Fin k → Int) : Prop :=
  ∀ i, m i = true → x i = 0

theorem encode_canonical {k : Nat} (v : Fin k → Value) :
    Canonical (encodeMask v) (encodePayload v) := by
  intro i
  cases h : v i <;> simp [encodeMask, encodePayload, h]

theorem decode_encode {k : Nat} (v : Fin k → Value) :
    decode (encodeMask v) (encodePayload v) = v := by
  funext i
  cases h : v i <;> simp [decode, encodeMask, encodePayload, h]

theorem encodeMask_decode {k : Nat} (m : Mask k) (x : Fin k → Int) :
    encodeMask (decode m x) = m := by
  funext i
  cases h : m i <;> simp [encodeMask, decode, h]

theorem encodePayload_decode {k : Nat} (m : Mask k) (x : Fin k → Int)
    (hc : Canonical m x) : encodePayload (decode m x) = x := by
  funext i
  cases h : m i with
  | false => simp [encodePayload, decode, h]
  | true => simp [encodePayload, decode, h, hc i h]

theorem encode_injective {k : Nat} : Function.Injective (@encode k) := by
  intro v w h
  have hm : encodeMask v = encodeMask w := congrArg Prod.fst h
  have hx : encodePayload v = encodePayload w := congrArg Prod.snd h
  rw [← decode_encode v, hm, hx, decode_encode w]

theorem bottom_zero_distinct :
    encode (fun _ : Fin 1 => (none : Value)) ≠ encode (fun _ : Fin 1 => some 0) := by
  intro h
  have e := congrFun (encode_injective h) (0 : Fin 1)
  cases e

def bottomFlag {k c : Nat} (oldMask newMask : Mask k) : Term k c → Bool
  | .input => false
  | .old i => oldMask i
  | .new i => newMask i
  | .constant _ => false

def translateGuard {k c : Nat} (oldMask newMask : Mask k) : Guard k c → Guard k c
  | .truth => .truth
  | .equal s t =>
      if bottomFlag oldMask newMask s then
        if bottomFlag oldMask newMask t then .truth else .neg .truth
      else if bottomFlag oldMask newMask t then .neg .truth else .equal s t
  | .less s t =>
      if bottomFlag oldMask newMask s || bottomFlag oldMask newMask t then
        .neg .truth else .less s t
  | .neg g => .neg (translateGuard oldMask newMask g)
  | .conj g h => .conj (translateGuard oldMask newMask g) (translateGuard oldMask newMask h)

theorem term_eval_decode {k c : Nat} (constants : Fin c → Int) (input : Int)
    (m n : Mask k) (x y : Fin k → Int) (t : Term k c) :
    t.eval (fun j => some (constants j)) (some input) (decode m x) (decode n y) =
      if bottomFlag m n t then none else some (t.eval constants input x y) := by
  cases t <;> rfl

theorem guard_eval_decode_iff {k c : Nat} (constants : Fin c → Int) (input : Int)
    (m n : Mask k) (x y : Fin k → Int) (g : Guard k c) :
    g.eval (fun j => some (constants j)) (some input) (decode m x) (decode n y) ↔
      (translateGuard m n g).eval constants input x y := by
  induction g with
  | truth => rfl
  | equal s t =>
      cases hs : bottomFlag m n s <;> cases ht : bottomFlag m n t <;>
        simp [translateGuard, Guard.eval, term_eval_decode, hs, ht]
  | less s t =>
      cases hs : bottomFlag m n s <;> cases ht : bottomFlag m n t <;>
        simp [translateGuard, Guard.eval, term_eval_decode, hs, ht, LT.lt]
  | neg g ih => exact not_congr ih
  | conj g h ihg ihh => exact and_congr ihg ihh

theorem guard_eval_encode_iff {k c : Nat} (constants : Fin c → Int) (input : Int)
    (old new : Fin k → Value) (g : Guard k c) :
    g.eval (fun j => some (constants j)) (some input) old new ↔
      (translateGuard (encodeMask old) (encodeMask new) g).eval constants input
        (encodePayload old) (encodePayload new) := by
  simpa only [decode_encode] using
    guard_eval_decode_iff constants input (encodeMask old) (encodeMask new)
      (encodePayload old) (encodePayload new) g

end RegisterAutomata.BottomInteger
