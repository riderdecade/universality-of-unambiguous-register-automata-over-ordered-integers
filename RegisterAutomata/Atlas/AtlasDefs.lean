import Mathlib.Data.List.OfFn
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fin.Basic

/-!
Definitions copied, unchanged, from the TCS500 Lean statements
(github.com/vaclavrozhon/atlas, branch `codex/tcs500-lean`, commit ef13e62,
files `Atlas500/GroupA/{Computation,Logic,Trees}.lean`). They are needed to
state `AtlasA.TCS0136`. Only the lines from those files that the statement
depends on are included.
-/

/-! A read-only endmarked input, finitely many two-way work tapes, finite transition
tables, and a write-only output port. A split chooses one of exactly two moves.
A run reports the interval of visited cells on each tape, including its initial cell. -/
namespace AtlasA

abbrev Bits := List Bool
abbrev Lang := Bits → Prop
def pack (x : Bits) : Bits := List.replicate x.length true ++ false :: x
def pair (x y : Bits) := pack x ++ y
def tuple (xs : List Bits) := xs.flatMap pack
def bin (n : Nat) : Bits := (List.range (n.log2+1)).reverse.map n.testBit
def codeNat (n : Nat) := pack (bin n)
def logSize (n : Nat) := (n+1).log2+1

inductive Motion | left | stay | right deriving DecidableEq
def shift (p : Int) : Motion → Int
  | .left => p-1 | .stay => p | .right => p+1

inductive InSym | left | right | bit (b : Bool)
inductive Operation (Q Γ I : Type) where
  | halt (answer : Bool)
  | step (state : Q) (input : Motion) (write : I → Γ) (move : I → Motion) (emit : Option Bool)
inductive Branch (A : Type) where
  | one (a : A)
  | two (a b : A)
structure TM where
  states : Nat
  symbols : Nat
  tapes : Nat
  table : Fin (states+1) → InSym → (Fin tapes → Fin (symbols+1)) →
    Branch (Operation (Fin (states+1)) (Fin (symbols+1)) (Fin tapes))

structure Config (M : TM) where
  q : Fin (M.states+1)
  p : Int
  head : Fin M.tapes → Int
  tape : Fin M.tapes → Int → Fin (M.symbols+1)
  lo : Fin M.tapes → Int
  hi : Fin M.tapes → Int
  trail : Bits
  outRev : Bits

def initial (M : TM) : Config M :=
  ⟨0,0,fun _ => 0,fun _ _ => 0,fun _ => 0,fun _ => 0,[],[]⟩
def symbolAt (x : Bits) (i : Int) : InSym :=
  if i ≤ 0 then .left else match x[i.toNat-1]? with | none => .right | some b => .bit b

def spaceUsed {M : TM} (s : Config M) : Nat :=
  (List.ofFn fun i => (s.hi i - s.lo i + 1).toNat).sum

structure Result where
  yes : Bool
  work : Nat
  path : Bits
  output : Bits
  deriving DecidableEq

def TM.exec (M : TM) (x : Bits) (oracle : Nat → Bool) : Nat → Config M → Option Result
  | 0, _ => none
  | fuel+1, s =>
    let selection := M.table s.q (symbolAt x s.p) fun i => s.tape i (s.head i)
    let (op, trail) := match selection with
      | .one op => (op, s.trail)
      | .two a b => let pick := oracle s.trail.length; (if pick then b else a, pick :: s.trail)
    match op with
    | .halt yes => some ⟨yes, spaceUsed s, trail, s.outRev.reverse⟩
    | .step q idir write move emit =>
      let head i := shift (s.head i) (move i)
      M.exec x oracle fuel {
        q, p := max 0 (min ((x.length+1 : Nat) : Int) (shift s.p idir)), head
        tape := fun i j => if j = s.head i then write i else s.tape i j
        lo := fun i => min (s.lo i) (head i), hi := fun i => max (s.hi i) (head i)
        trail, outRev := match emit with | none => s.outRev | some b => b :: s.outRev }

def Deterministic (M : TM) := ∀ q a t, ∃ op, M.table q a t = .one op

def intCode (z : Int) := [decide (z<0)] ++ codeNat z.natAbs
def unaryNat (n : Nat) := List.replicate n true ++ [false]
inductive Fml (Atom : Type) where
  | atom (p : Atom) | neg (f : Fml Atom) | both (f g : Fml Atom)
  | ex (var : Nat) (f : Fml Atom)
def Fml.code {A} (enc : A → Bits) : Fml A → Bits
  | .atom p => [false,false] ++ enc p | .neg f => [false,true] ++ f.code enc
  | .both f g => [true,false] ++ f.code enc ++ g.code enc
  | .ex i f => [true,true] ++ codeNat i ++ f.code enc
def Fml.scoped {A} (args : A → List Nat) : Fml A → List Nat → Prop
  | .atom p, bound => ∀ i ∈ args p, i ∈ bound | .neg f, b => f.scoped args b
  | .both f g, b => f.scoped args b ∧ g.scoped args b | .ex i f, b => f.scoped args (i::b)
def Fml.all {A} (ok : A → Prop) (vars : Nat → Prop) : Fml A → Prop
  | .atom p => ok p | .neg f => f.all ok vars | .both f g => f.all ok vars ∧ g.all ok vars
  | .ex i f => vars i ∧ f.all ok vars
def Fml.eval {A D} (val : A → (Nat → D) → Prop) : Fml A → (Nat → D) → Prop
  | .atom p, v => val p v | .neg f, v => ¬ f.eval val v
  | .both f g, v => f.eval val v ∧ g.eval val v
  | .ex i f, v => ∃ x, f.eval val (Function.update v i x)

inductive RTerm (k : Nat) | datum | old (i : Fin k) | new (i : Fin k) | z (c : Int)
def RTerm.code {k} : RTerm k → Bits
  | .datum => codeNat 0 | .old i => codeNat 1 ++ codeNat i.val | .new i => codeNat 2 ++ codeNat i.val | .z c => codeNat 3 ++ intCode c
def RTerm.val {k} (z : Int) (o v : Fin k → Int) : RTerm k → Int | .datum => z | .old i => o i | .new i => v i | .z c => c
abbrev Guard (k : Nat) := Fml (Option (Bool × RTerm k × RTerm k))
structure RegAut (a n k : Nat) where
  start : Fin n
  final : Fin n → Bool
  table : Fin n → Fin a → Fin n → Guard k
  valid : ∀ i s j, (table i s j).all (fun _ => True) (fun _ => False)
def guardByte {k} : Option (Bool × RTerm k × RTerm k) → Bits
  | none => [false] | some (b,u,v) => [true,b] ++ u.code ++ v.code
def RegAut.code {a n k} (A : RegAut a n k) := [a,n,k,A.start.val].flatMap codeNat ++ List.ofFn A.final ++
  (List.ofFn fun i => (List.ofFn fun l => (List.ofFn fun j => (A.table i l j).code guardByte).flatten).flatten).flatten
def RegAut.run {a n k} (A : RegAut a n k) (w : List (Fin a × Int))
    (p : Fin (w.length+1) → Fin n × (Fin k → Int)) :=
  p 0=(A.start,fun _ => 0) ∧ A.final (p (Fin.last _)).1=true ∧
  ∀ i : Fin w.length, let (q,o):=p i.castSucc; let (r,v):=p i.succ; let (l,z):=w[i]
    (A.table q l r).eval (fun g (_ : Nat→Unit) => match g with | none => True | some (b,s,t) => if b then s.val z o v<t.val z o v else s.val z o v=t.val z o v) (fun _ => ())
def TCS0136 := ∃ M : TM, Deterministic M ∧ ∀ (a n k : Nat) (A : RegAut a n k), 0<a →
  (∀ w p q, A.run w p → A.run w q → p=q) → ∃ t r, M.exec A.code (fun _=>false) t (initial M)=some r ∧ (r.yes=true ↔ ∀ w, ∃ p, A.run w p)

end AtlasA
