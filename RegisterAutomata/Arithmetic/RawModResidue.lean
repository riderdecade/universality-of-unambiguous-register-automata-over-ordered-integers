import RegisterAutomata.Arithmetic.RawModPowerBound

namespace RegisterAutomata.RawMod

theorem entry_cast_of_matrix (M : Nat → Nat → Nat) (m n e : Nat)
    (A : Matrix (Fin n) (Fin n) Int)
    (h : ∀ i j, (M i.val j.val : ZMod m) = (A i j : ZMod m)) (i j : Fin n) :
    (entry M m n e i.val j.val : ZMod m) = MatrixEntry.modEntry m A e i j := by
  have he : matrix M m n = (fun x y => (A x y : ZMod m)) := by
    funext x y
    exact h x y
  rw [entry_cast,he,MatrixEntry.modEntry,MatrixEntry.entry_eq]

def residue (M : Nat → Nat → Nat) (u v : Nat → Nat) (m n L : Nat) : Nat :=
  sum (fun e => sum (fun j =>
    sum (fun i => (u i % m)*entry M m n e i j) m n * (v j % m)) m n) m (L+1)

theorem residue_cast (M : Nat → Nat → Nat) (u v : Nat → Nat) (m n L : Nat)
    (A : Matrix (Fin n) (Fin n) Int) (a : Matrix Unit (Fin n) Int) (b : Matrix (Fin n) Unit Int)
    (hM : ∀ i j, (M i.val j.val : ZMod m) = (A i j : ZMod m))
    (hu : ∀ i, (u i.val : ZMod m) = (a () i : ZMod m))
    (hv : ∀ i, (v i.val : ZMod m) = (b i () : ZMod m)) :
    (residue M u v m n L : ZMod m) = MatrixResidue.residue m A a b L := by
  unfold residue MatrixResidue.residue
  rw [sum_cast,MatrixEntry.sumFin_eq,MatrixEntry.foldSum_eq,zero_add,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro e _
  rw [sum_cast]
  apply congrArg MatrixEntry.sumFin
  funext j
  rw [Nat.cast_mul,ZMod.natCast_mod,hv,sum_cast]
  congr 1
  apply congrArg MatrixEntry.sumFin
  funext i
  rw [Nat.cast_mul,ZMod.natCast_mod,hu,entry_cast_of_matrix M m n e.val A hM]

theorem residue_lt (M : Nat → Nat → Nat) (u v : Nat → Nat) {m : Nat} (hm : 0<m) (n L : Nat) :
    residue M u v m n L < m := sum_lt _ hm _

theorem residue_zero_iff (M : Nat → Nat → Nat) (u v : Nat → Nat) {m : Nat} (hm : 0<m) (n L : Nat)
    (A : Matrix (Fin n) (Fin n) Int) (a : Matrix Unit (Fin n) Int) (b : Matrix (Fin n) Unit Int)
    (hM : ∀ i j, (M i.val j.val : ZMod m) = (A i j : ZMod m))
    (hu : ∀ i, (u i.val : ZMod m) = (a () i : ZMod m))
    (hv : ∀ i, (v i.val : ZMod m) = (b i () : ZMod m)) :
    residue M u v m n L = 0 ↔ MatrixResidue.residue m A a b L = 0 := by
  rw [← residue_cast M u v m n L A a b hM hu hv]
  constructor
  · intro hz
    rw [hz,Nat.cast_zero]
  · intro hz
    have hh := congrArg ZMod.val hz
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (residue_lt M u v hm n L),ZMod.val_zero] using hh

end RegisterAutomata.RawMod
