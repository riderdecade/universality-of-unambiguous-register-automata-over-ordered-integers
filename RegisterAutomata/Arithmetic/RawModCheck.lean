import RegisterAutomata.Arithmetic.RawModResidue

namespace RegisterAutomata.RawMod

def checkThrough (M : Nat → Nat → Nat) (u v : Nat → Nat → Nat) (n L : Nat) : Nat → Bool
  | 0 => true
  | m+1 => decide (residue M (u (m+1)) (v (m+1)) (m+1) n L = 0) && checkThrough M u v n L m

theorem checkThrough_eq (M : Nat → Nat → Nat) (u v : Nat → Nat → Nat) (n L B : Nat)
    (A : Matrix (Fin n) (Fin n) Int) (a : Matrix Unit (Fin n) Int) (b : Matrix (Fin n) Unit Int)
    (hM : ∀ m, 0<m → ∀ i j, (M i.val j.val : ZMod m) = (A i j : ZMod m))
    (hu : ∀ m, 0<m → ∀ i, (u m i.val : ZMod m) = (a () i : ZMod m))
    (hv : ∀ m, 0<m → ∀ i, (v m i.val : ZMod m) = (b i () : ZMod m)) :
    checkThrough M u v n L B = MatrixResidue.checkThrough A a b L B := by
  induction B with
  | zero => rfl
  | succ B ih =>
      have hp : 0<B+1 := by omega
      have he := residue_zero_iff M (u (B+1)) (v (B+1)) hp n L A a b
        (hM (B+1) hp) (hu (B+1) hp) (hv (B+1) hp)
      simp only [checkThrough,MatrixResidue.checkThrough,ih]
      simp only [he]

def checkZero (M : Nat → Nat → Nat) (u v : Nat → Nat → Nat) (n L H : Nat) : Bool :=
  checkThrough M u v n L (4*(H+1))

theorem checkZero_eq (M : Nat → Nat → Nat) (u v : Nat → Nat → Nat) (n L H : Nat)
    (A : Matrix (Fin n) (Fin n) Int) (a : Matrix Unit (Fin n) Int) (b : Matrix (Fin n) Unit Int)
    (hM : ∀ m, 0<m → ∀ i j, (M i.val j.val : ZMod m) = (A i j : ZMod m))
    (hu : ∀ m, 0<m → ∀ i, (u m i.val : ZMod m) = (a () i : ZMod m))
    (hv : ∀ m, 0<m → ∀ i, (v m i.val : ZMod m) = (b i () : ZMod m)) :
    checkZero M u v n L H = MatrixResidue.checkZero A a b L H :=
  checkThrough_eq M u v n L _ A a b hM hu hv

theorem checkZero_iff (M : Nat → Nat → Nat) (u v : Nat → Nat → Nat) (n L H : Nat)
    (A : Matrix (Fin n) (Fin n) Int) (a : Matrix Unit (Fin n) Int) (b : Matrix (Fin n) Unit Int)
    (hM : ∀ m, 0<m → ∀ i j, (M i.val j.val : ZMod m) = (A i j : ZMod m))
    (hu : ∀ m, 0<m → ∀ i, (u m i.val : ZMod m) = (a () i : ZMod m))
    (hv : ∀ m, 0<m → ∀ i, (v m i.val : ZMod m) = (b i () : ZMod m))
    (h0 : 0 ≤ MatrixResidue.total A a b L) (hH : MatrixResidue.total A a b L < (2 : Int)^H) :
    checkZero M u v n L H = true ↔ MatrixResidue.total A a b L = 0 := by
  rw [checkZero_eq M u v n L H A a b hM hu hv]
  exact MatrixResidue.checkZero_iff A a b L H h0 hH

end RegisterAutomata.RawMod
