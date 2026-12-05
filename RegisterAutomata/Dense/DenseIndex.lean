import RegisterAutomata.Arithmetic.MatrixBound
import Mathlib.Logic.Equiv.Fin.Basic

/-! Explicit finite numbering: index0 is bottom and indices1,...,L are the
rational representatives. Inverse uses rational floor, not classical choice. -/
namespace RegisterAutomata.DenseIndex
attribute [local instance] Dense.valueLT

abbrev Value (L : Nat) := DenseFinite.Value (DenseMatrix.representatives L)

@[simp] theorem floor_nat (i : Nat) : (i : Rat).floor.toNat = i := by
  change ((i : Int) : Rat).floor.toNat = i
  rw [Rat.floor_intCast]
  rfl

theorem mem_representatives {L : Nat} {z : Rat} (h : z ∈ DenseMatrix.representatives L) :
    ∃ i : Nat, i < L ∧ z = ((i+1 : Nat) : Rat) := by
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
  exact ⟨i,Finset.mem_range.mp hi,he.symm⟩

def valueOfIndex {L : Nat} (i : Fin (L+1)) : Value L :=
  if h : i.val = 0 then DenseFinite.bottom _
  else ⟨some (i.val : Rat), by
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    refine ⟨(i.val : Rat), ?_, rfl⟩
    apply Finset.mem_image.mpr
    exact ⟨i.val-1, Finset.mem_range.mpr (by omega), by congr 1; omega⟩⟩

def indexNumber : Dense.Value → Nat
  | none => 0
  | some z => z.floor.toNat

def indexOfValue {L : Nat} (v : Value L) : Fin (L+1) :=
  ⟨indexNumber v.val, by
    cases hv : v.val with
    | none => simp [indexNumber]
    | some z =>
      have hm : z ∈ DenseMatrix.representatives L := by
        have h := v.property
        simp only [DenseFinite.values, hv, Finset.mem_insert, Option.some_ne_none, false_or] at h
        obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
        simpa only [Option.some.inj he] using hx
      obtain ⟨i,hi,rfl⟩ := mem_representatives hm
      simpa only [indexNumber, floor_nat] using Nat.succ_lt_succ hi⟩

theorem index_value {L : Nat} (i : Fin (L+1)) : indexOfValue (valueOfIndex i) = i := by
  apply Fin.ext
  by_cases h : i.val = 0
  · simp [valueOfIndex,h,indexOfValue,indexNumber,DenseFinite.bottom]
  · simp [valueOfIndex,h,indexOfValue,indexNumber]

theorem value_index {L : Nat} (v : Value L) : valueOfIndex (indexOfValue v) = v := by
  apply Subtype.ext
  cases hv : v.val with
  | none => simp [indexOfValue,hv,valueOfIndex,indexNumber,DenseFinite.bottom]
  | some z =>
      have hm : z ∈ DenseMatrix.representatives L := by
        have h := v.property
        simp only [DenseFinite.values,hv,Finset.mem_insert,Option.some_ne_none,false_or] at h
        obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
        simpa only [Option.some.inj he] using hx
      obtain ⟨i,hi,hz⟩ := mem_representatives hm
      simp only [indexOfValue,hv,indexNumber,hz,floor_nat]
      simp [valueOfIndex]

def valueEquiv (L : Nat) : Fin (L+1) ≃ Value L where
  toFun := valueOfIndex
  invFun := indexOfValue
  left_inv := index_value
  right_inv := value_index

def configurationEquiv (q k L : Nat) : Fin (q*(L+1)^k) ≃ Configuration (Value L) q k :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _)
    (finFunctionFinEquiv.symm.trans (Equiv.piCongrRight (fun _ => valueEquiv L))))

def pairEquiv (q₁ k₁ q₂ k₂ L : Nat) : Fin (q₁*(L+1)^k₁ + q₂*(L+1)^k₂) ≃
    (Configuration (Value L) q₁ k₁ ⊕ Configuration (Value L) q₂ k₂) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (configurationEquiv q₁ k₁ L) (configurationEquiv q₂ k₂ L))

def squareEquiv (q₁ k₁ q₂ k₂ L : Nat) :
    Fin ((q₁*(L+1)^k₁ + q₂*(L+1)^k₂)*(q₁*(L+1)^k₁ + q₂*(L+1)^k₂)) ≃
    ((Configuration (Value L) q₁ k₁ ⊕ Configuration (Value L) q₂ k₂) ×
     (Configuration (Value L) q₁ k₁ ⊕ Configuration (Value L) q₂ k₂)) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (pairEquiv q₁ k₁ q₂ k₂ L) (pairEquiv q₁ k₁ q₂ k₂ L))

end RegisterAutomata.DenseIndex
