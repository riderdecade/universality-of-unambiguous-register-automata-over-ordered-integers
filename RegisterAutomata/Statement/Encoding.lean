import RegisterAutomata.Statement.Input
import RegisterAutomata.Statement.BinaryCodec
import Mathlib.Data.List.OfFn

/-!
# The input encoding

An automaton is turned into first-order data and then into a bit string. Each
guard becomes a postfix program: a list of triples `(opcode, slot, slot)` with
opcodes 0 (true), 1 (equal), 2 (less), 3 (not) and 4 (and). The slots number
the input datum, the old registers, the new registers and the constants, in this
order. The transition table lists a guard for every (state, letter, state).
-/

namespace RegisterAutomata.PostfixGuard

/-- One instruction of a postfix guard program: an opcode and two slots. -/
abbrev Instruction := Nat × Nat × Nat

def compile {k c : Nat} (slot : Term k c → Nat) : Guard k c → List Instruction
  | .truth => [(0,0,0)]
  | .equal s t => [(1,slot s,slot t)]
  | .less s t => [(2,slot s,slot t)]
  | .neg g => compile slot g ++ [(3,0,0)]
  | .conj g h => compile slot g ++ compile slot h ++ [(4,0,0)]

def slots {k c : Nat} : Term k c → Nat
  | .input => 0
  | .old i => 1 + i.val
  | .new i => 1 + k + i.val
  | .constant i => 1 + k + k + i.val

end RegisterAutomata.PostfixGuard

namespace RegisterAutomata.WireAutomaton

abbrev Program := List PostfixGuard.Instruction
abbrev Table := List (List (List Program))
abbrev Machine := (Nat × Nat × Nat) × List Bool × Table

/-- Sign-magnitude constants: true means negative. Negative zero is harmless. -/
abbrev SignedConstant := Bool × Nat

def signedConstant (z : Int) : SignedConstant := (decide (z < 0),z.natAbs)

def encodeTable {a q k c : Nat} (A : Automaton a q k c) : Table :=
  List.ofFn fun s => List.ofFn fun x => List.ofFn fun t =>
    PostfixGuard.compile PostfixGuard.slots (A.guard s x t)

def encodeSource {a q k c : Nat} (A : Automaton a q k c) : Machine :=
  ((q,k,A.initial.val),List.ofFn A.final,encodeTable A)

def sourceConstants (I : IntegerInput) : List SignedConstant :=
  List.ofFn fun j => signedConstant (I.constants j)

/-- An input as first-order data: the named constants, the alphabet size, and
the automaton (state and register counts, initial state, final flags and the
guard table). -/
abbrev IntegerWire := List SignedConstant × Nat × Machine

def integerWire (I : IntegerInput) : IntegerWire :=
  (sourceConstants I,I.alphabetSize,encodeSource I.automaton)

end RegisterAutomata.WireAutomaton

namespace RegisterAutomata.IntegerBinary
open WireAutomaton BinaryCodec

def triple : Codec (Nat × Nat × Nat) := pair nat (pair nat nat)
def program : Codec Program := list triple
def row : Codec (List Program) := list program
def stateRow : Codec (List (List Program)) := list row
def table : Codec Table := list stateRow
def constant : Codec SignedConstant := pair bool nat
def constants : Codec (List SignedConstant) := list constant
def machine : Codec Machine := pair triple (pair (list bool) table)
def integer : Codec IntegerWire := pair constants (pair nat machine)
def encode (p : IntegerWire) : List Bool := integer.write p
def decode (bs : List Bool) : Option IntegerWire := do
  let (p,rest) ← integer.read bs
  if rest=[] then return p else none

theorem read_encode (p : IntegerWire) (tail : List Bool) :
    integer.read (encode p ++ tail) = some (p,tail) := integer.read_write p tail

theorem decode_encode (p : IntegerWire) : decode (encode p) = some p := by
  have h := read_encode p []
  simp only [List.append_nil] at h
  simp [decode,h]

theorem encode_injective : Function.Injective encode := write_injective integer

end RegisterAutomata.IntegerBinary
