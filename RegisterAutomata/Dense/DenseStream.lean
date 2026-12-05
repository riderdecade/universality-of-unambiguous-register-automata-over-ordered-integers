import RegisterAutomata.Dense.DenseProgram

/-! A numeric-counter alphabet sum for the actual square-matrix entry.
This removes the finite alphabet enumeration from that entry definition and
the representative-set cardinality computation from the height. -/
namespace RegisterAutomata.DenseStream
open scoped BigOperators Kronecker
attribute [local instance] Dense.valueLT

def realIndex {L : Nat} (v : ↥(DenseMatrix.representatives L)) : Fin L :=
  ⟨v.val.floor.toNat-1, by
    obtain ⟨i,hi,hz⟩ := DenseIndex.mem_representatives v.property
    simpa only [hz,DenseIndex.floor_nat,Nat.add_sub_cancel] using hi⟩

theorem realIndex_indexValue {L : Nat} (i : Fin L) :
    realIndex (DenseMatrix.indexValue i) = i := by
  apply Fin.ext
  change ((i.val+1 : Nat) : Rat).floor.toNat-1 = i.val
  rw [DenseIndex.floor_nat]
  omega

theorem indexValue_realIndex {L : Nat} (v : ↥(DenseMatrix.representatives L)) :
    DenseMatrix.indexValue (realIndex v) = v := by
  apply Subtype.ext
  obtain ⟨i,hi,hz⟩ := DenseIndex.mem_representatives v.property
  change (((v.val.floor.toNat-1)+1 : Nat) : Rat) = v.val
  rw [hz,DenseIndex.floor_nat]
  simp

def realEquiv (L : Nat) : Fin L ≃ ↥(DenseMatrix.representatives L) where
  toFun := DenseMatrix.indexValue
  invFun := realIndex
  left_inv := realIndex_indexValue
  right_inv := indexValue_realIndex

def letterEquiv (a L : Nat) : Fin (a*L) ≃ Letter ↥(DenseMatrix.representatives L) a :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (realEquiv L))

theorem card_representatives (L : Nat) : (DenseMatrix.representatives L).card = L := by
  simpa only [Fintype.card_coe,Fintype.card_fin] using (Fintype.card_congr (realEquiv L)).symm

variable {a q₁ q₂ k₁ k₂ : Nat}

def matrix (A : Automaton a q₁ k₁ 0) (B : Automaton a q₂ k₂ 0) (L : Nat) :
    Matrix (Fin (DenseProgram.size q₁ k₁ q₂ k₂ L))
      (Fin (DenseProgram.size q₁ k₁ q₂ k₂ L)) Int :=
  fun i j =>
    let p := DenseIndex.squareEquiv q₁ k₁ q₂ k₂ L i
    let r := DenseIndex.squareEquiv q₁ k₁ q₂ k₂ L j
    MatrixEntry.sumFin (fun x : Fin (a*L) =>
      let t := DenseMatrix.transition (DenseMatrix.representatives L) A B (letterEquiv a L x)
      t p.1 r.1 * t p.2 r.2)

theorem matrix_eq (A : Automaton a q₁ k₁ 0) (B : Automaton a q₂ k₂ 0) (L : Nat) :
    matrix A B L = DenseProgram.matrix A B L := by
  funext i j
  simp only [matrix,MatrixEntry.sumFin_eq,DenseProgram.matrix,
    Matrix.submatrix_apply,MatrixSquare.squareTransition,Matrix.sum_apply,Matrix.kroneckerMap_apply]
  exact (letterEquiv a L).sum_comp (fun x =>
    DenseMatrix.transition (DenseMatrix.representatives L) A B x
      (DenseIndex.squareEquiv q₁ k₁ q₂ k₂ L i).1 (DenseIndex.squareEquiv q₁ k₁ q₂ k₂ L j).1 *
    DenseMatrix.transition (DenseMatrix.representatives L) A B x
      (DenseIndex.squareEquiv q₁ k₁ q₂ k₂ L i).2 (DenseIndex.squareEquiv q₁ k₁ q₂ k₂ L j).2)

def check (A : Automaton a q₁ k₁ 0) (B : Automaton a q₂ k₂ 0) (L : Nat) : Bool :=
  MatrixResidue.checkZero (matrix A B L) (DenseProgram.initial A B L)
    (DenseProgram.final A B L) L (MatrixBound.height (a*L) L)

theorem check_eq (A : Automaton a q₁ k₁ 0) (B : Automaton a q₂ k₂ 0) (L : Nat) :
    check A B L = DenseProgram.check A B L := by
  simp only [check,DenseProgram.check,matrix_eq,DenseMatrix.squareHeight,card_representatives]

def decideEquivalent (A : Automaton a q₁ k₁ 0) (B : Automaton a q₂ k₂ 0) : Bool :=
  check A B (Dense.equivalenceBound q₁ k₁ q₂ k₂)

theorem decideEquivalent_correct (A : Automaton a q₁ k₁ 0) (B : Automaton a q₂ k₂ 0)
    (hA : Dense.Unambiguous A) (hB : Dense.Unambiguous B) :
    decideEquivalent A B = true ↔ Dense.Equivalent A B := by
  rw [decideEquivalent,check_eq]
  exact DenseProgram.decideEquivalent_correct A B hA hB

end RegisterAutomata.DenseStream
