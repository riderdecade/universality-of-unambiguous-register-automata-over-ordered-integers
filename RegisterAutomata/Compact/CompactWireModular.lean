import RegisterAutomata.Compact.CompactWireSquareBoundary
import RegisterAutomata.Arithmetic.RawModCheck

namespace RegisterAutomata.CompactWire
open WireAutomaton

def signedResidue (z : Int) (m : Nat) : Nat :=
  if z=0 then 0 else if z=1 then 1%m else (m-1)%m

theorem signedResidue_primrec : Primrec₂ signedResidue :=
  Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 1))
      (Primrec.nat_mod.comp (Primrec.const 1) Primrec.snd)
      (Primrec.nat_mod.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)) Primrec.snd))

theorem signedResidue_cast (z : Int) {m : Nat} (hm : 0<m) (hz : z=-1 ∨ z=0 ∨ z=1) :
    (signedResidue z m : ZMod m) = (z : ZMod m) := by
  rcases hz with rfl | rfl | rfl
  · simp [signedResidue,Nat.cast_sub (by omega : 1≤m)]
  · simp [signedResidue]
  · simp [signedResidue,ZMod.natCast_mod]

theorem signedProduct_range (x y : Int) :
    signedProduct x y = -1 ∨ signedProduct x y = 0 ∨ signedProduct x y = 1 := by
  unfold signedProduct
  split_ifs <;> simp

def initialResidue (v : BoundaryArgs) (m : Nat) : Nat := signedResidue (squareInitial v) m
def finalResidue (v : BoundaryArgs) (m : Nat) : Nat := signedResidue (squareFinal v) m

theorem initialResidue_cast (v : BoundaryArgs) {m : Nat} (hm : 0<m) :
    (initialResidue v m : ZMod m) = (squareInitial v : ZMod m) :=
  signedResidue_cast _ hm (signedProduct_range _ _)

theorem finalResidue_cast (v : BoundaryArgs) {m : Nat} (hm : 0<m) :
    (finalResidue v m : ZMod m) = (squareFinal v : ZMod m) :=
  signedResidue_cast _ hm (signedProduct_range _ _)

def modularCheck (v : CompileArgs × Nat) : Bool :=
  RawMod.checkZero (fun i j => squareEntry (v.1,v.2,i,j))
    (fun m i => initialResidue (v.1,v.2,i) m) (fun m i => finalResidue (v.1,v.2,i) m)
    (pairConfigs v*pairConfigs v) v.2 (MatrixBound.height (alphabetSize v.1*v.2) v.2)

theorem modularCheck_spec {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (L : Nat) :
    modularCheck (compileInput spec A,L) =
      DenseStream.check (Compact.arithmeticCompile spec A)
        (Compact.arithmeticCompile spec (Compact.trivialAutomaton a c)) L := by
  unfold modularCheck DenseStream.check
  apply RawMod.checkZero_eq
  · intro m _ i j
    have h := squareEntry_spec spec A i j
    simpa only [Int.cast_natCast] using congrArg (fun z : Int => (z : ZMod m)) h
  · intro m hm i
    rw [initialResidue_cast _ hm,squareInitial_spec]
  · intro m hm i
    rw [finalResidue_cast _ hm,squareFinal_spec]

end RegisterAutomata.CompactWire
