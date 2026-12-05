import RegisterAutomata.Computability.RawModPowerComputable
import RegisterAutomata.Arithmetic.RawModResidue

set_option maxHeartbeats 400000

namespace RegisterAutomata.CompactWire
open WireAutomaton

abbrev MatrixParams := CompileArgs × Nat
abbrev ModularEntryArgs := MatrixParams × Nat × Nat × Nat × Nat

theorem squareFamily_primrec : Primrec (fun p : MatrixParams × Nat × Nat =>
    squareEntry (p.1.1,p.1.2,p.2.1,p.2.2)) :=
  squareEntry_primrec.comp ((Primrec.fst.comp Primrec.fst).pair
    ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))

/-- Only the bounds check is added to the actual scalar entry program.
The table used to prove PR is not evaluated by this definition. -/
def boundedSquareEntry (p : ModularEntryArgs) : Nat :=
  RawMod.boundedEntry (fun i j => squareEntry (p.1.1,p.1.2,i,j)) p.2.1
    (pairConfigs p.1*pairConfigs p.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2

section ProofPR
attribute [local irreducible] squareEntry RawMod.boundedEntry pairConfigs

theorem boundedSquareEntry_primrec : Primrec boundedSquareEntry := by
  have hm : Primrec (fun p : ModularEntryArgs => p.2.1) := Primrec.fst.comp Primrec.snd
  have he : Primrec (fun p : ModularEntryArgs => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hi : Primrec (fun p : ModularEntryArgs => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hj : Primrec (fun p : ModularEntryArgs => p.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hn : Primrec (fun p : ModularEntryArgs => pairConfigs p.1*pairConfigs p.1) :=
    Primrec.nat_mul.comp (pairConfigs_primrec.comp Primrec.fst) (pairConfigs_primrec.comp Primrec.fst)
  have hargs : Primrec (fun p : ModularEntryArgs =>
      (p.1,p.2.1,pairConfigs p.1*pairConfigs p.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2) :
      ModularEntryArgs → RawMod.EntryArgs MatrixParams) :=
    Primrec.fst.pair (hm.pair (hn.pair (he.pair (hi.pair hj))))
  have hb := RawMod.boundedEntry_primrec
    (fun p : MatrixParams => fun i j => squareEntry (p.1,p.2,i,j)) squareFamily_primrec
  apply (hb.comp hargs).of_eq
  intro p
  unfold boundedSquareEntry
  rfl

theorem boundedSquareEntry_computable : Computable boundedSquareEntry := boundedSquareEntry_primrec.to_comp
end ProofPR

attribute [local irreducible] squareEntry

theorem boundedSquareEntry_eq (p : MatrixParams) (m e i j : Nat)
    (hi : i<pairConfigs p*pairConfigs p) (hj : j<pairConfigs p*pairConfigs p) :
    boundedSquareEntry (p,m,e,i,j) =
      RawMod.entry (fun x y => squareEntry (p.1,p.2,x,y)) m (pairConfigs p*pairConfigs p) e i j :=
  RawMod.boundedEntry_eq _ _ _ _ _ _ hi hj

theorem boundedSquareEntry_spec {a q k c s L : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (m e : Nat)
    (i j : Fin (DenseProgram.size (q*(s+2)^k+1) (k+1) 2 1 L)) :
    (boundedSquareEntry ((compileInput spec A,L),m,e,i.val,j.val) : ZMod m) =
      MatrixEntry.modEntry m (DenseStream.matrix (Compact.arithmeticCompile spec A)
        (Compact.arithmeticCompile spec (Compact.trivialAutomaton a c)) L) e i j := by
  have hn : pairConfigs (compileInput spec A,L)*pairConfigs (compileInput spec A,L) =
      DenseProgram.size (q*(s+2)^k+1) (k+1) 2 1 L := by
    rfl
  rw [boundedSquareEntry_eq _ _ _ _ _ (by simpa only [hn] using i.isLt) (by simpa only [hn] using j.isLt)]
  rw [hn]
  apply RawMod.entry_cast_of_matrix
  intro x y
  simpa only [Int.cast_natCast] using congrArg (fun z : Int => (z : ZMod m)) (squareEntry_spec spec A x y)

end RegisterAutomata.CompactWire
