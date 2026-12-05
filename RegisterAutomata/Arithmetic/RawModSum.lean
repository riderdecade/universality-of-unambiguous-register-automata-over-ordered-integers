import RegisterAutomata.Compact.CompactWireSquare

/-! A numeric scalar sum followed by reduction. No matrix is allocated.
The intermediate natural accumulator is not itself reduced after each item;
its eventual workspace bound is a separate obligation. -/
namespace RegisterAutomata.RawMod
open scoped BigOperators

def sum (f : Nat → Nat) (m n : Nat) : Nat := MatrixEntry.foldSum f n 0 % m

theorem sum_cast (f : Nat → Nat) (m n : Nat) :
    (sum f m n : ZMod m) = MatrixEntry.sumFin (fun i : Fin n => (f i.val : ZMod m)) := by
  rw [sum,ZMod.natCast_mod,MatrixEntry.foldSum_eq,zero_add,Nat.cast_sum,
    MatrixEntry.sumFin_eq,← Fin.sum_univ_eq_sum_range]

theorem sum_lt (f : Nat → Nat) {m : Nat} (hm : 0 < m) (n : Nat) : sum f m n < m :=
  Nat.mod_lt _ hm

theorem sum_primrec {α : Type} [Primcodable α] (f : α → Nat → Nat)
    (hf : Primrec₂ f) : Primrec (fun v : α × Nat × Nat => sum (f v.1) v.2.1 v.2.2) := by
  have hfold : Primrec (fun v : α × Nat × Nat => MatrixEntry.foldSum (f v.1) v.2.2 0) :=
    (CompactWire.foldSum_primrec f hf).comp
      (Primrec.fst.pair ((Primrec.snd.comp Primrec.snd).pair (Primrec.const 0)))
  exact Primrec.nat_mod.comp hfold (Primrec.fst.comp Primrec.snd)

theorem sum_congr {f g : Nat → Nat} (m n : Nat) (h : ∀ i, i < n → f i = g i) :
    sum f m n = sum g m n := by
  simp only [sum,MatrixEntry.foldSum_eq,zero_add]
  congr 1
  exact Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.mp hi))

theorem accumulator_bound (f : Nat → Nat) (n B : Nat) (h : ∀ i, i < n → f i ≤ B) :
    MatrixEntry.foldSum f n 0 ≤ n*B := by
  rw [MatrixEntry.foldSum_eq,zero_add]
  calc
    ∑ i ∈ Finset.range n, f i ≤ ∑ _i ∈ Finset.range n, B :=
      Finset.sum_le_sum (fun i hi => h i (Finset.mem_range.mp hi))
    _ = n*B := by simp

end RegisterAutomata.RawMod
