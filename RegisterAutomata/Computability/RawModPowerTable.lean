import RegisterAutomata.Arithmetic.RawModPower

/-! A finite layer table used only to certify primitive recursiveness.
It is NOT the scalar program's proposed low-space implementation. -/
namespace RegisterAutomata.RawMod

abbrev PowerTable := List (List (List Nat))

def lookup (t : PowerTable) (e i j : Nat) : Nat := ((t.getD e []).getD i []).getD j 0

def tabulate (E n : Nat) (f : Nat → Nat → Nat → Nat) : PowerTable :=
  (List.range (E+1)).map fun e => (List.range n).map fun i => (List.range n).map fun j => f e i j

theorem rangeMap_getD {α : Type} (f : Nat → α) (d : α) {i n : Nat} (h : i<n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range h]

theorem lookup_tabulate (E n : Nat) (f : Nat → Nat → Nat → Nat)
    {e i j : Nat} (he : e≤E) (hi : i<n) (hj : j<n) :
    lookup (tabulate E n f) e i j = f e i j := by
  have he' : e<E+1 := by omega
  simp only [lookup,tabulate,rangeMap_getD _ _ he',rangeMap_getD _ _ hi,rangeMap_getD _ _ hj]

def tableSquare (t : PowerTable) (m n d i j : Nat) : Nat :=
  sum (fun z => lookup t d i z * lookup t d z j) m n

def tableStep (M : Nat → Nat → Nat) (t : PowerTable) (m n e i j : Nat) : Nat :=
  if e=0 then (if i=j then 1 else 0)%m
  else if e%2=0 then tableSquare t m n (e/2) i j
  else sum (fun z => tableSquare t m n (e/2) i z * (M z j % m)) m n

def tablePower (M : Nat → Nat → Nat) (m n E : Nat) : Nat → PowerTable
  | 0 => tabulate E n (fun _ i j => (if i=j then 1 else 0)%m)
  | fuel+1 => tabulate E n (tableStep M (tablePower M m n E fuel) m n)

theorem lookup_tablePower (M : Nat → Nat → Nat) (m n E fuel : Nat)
    {e i j : Nat} (he : e≤E) (hi : i<n) (hj : j<n) :
    lookup (tablePower M m n E fuel) e i j = power M m n fuel e i j := by
  induction fuel generalizing e i j with
  | zero => rw [tablePower,lookup_tabulate E n _ he hi hj]; rfl
  | succ fuel ih =>
      rw [tablePower,lookup_tabulate E n _ he hi hj]
      have hd : e/2≤E := (Nat.div_le_self e 2).trans he
      have hs (x y : Nat) (hx : x<n) (hy : y<n) :
          tableSquare (tablePower M m n E fuel) m n (e/2) x y =
            sum (fun z => power M m n fuel (e/2) x z * power M m n fuel (e/2) z y) m n := by
        apply sum_congr
        intro z hz
        rw [ih hd hx hz,ih hd hz hy]
      by_cases hz : e=0
      · simp only [tableStep,power,if_pos hz]
      · simp only [tableStep,power,if_neg hz]
        split_ifs with hp
        · exact hs i j hi hj
        · apply sum_congr
          intro z hz
          rw [hs i z hi hz]

def boundedPower (M : Nat → Nat → Nat) (m n fuel e i j : Nat) : Nat :=
  if i<n ∧ j<n then power M m n fuel e i j else 0

theorem boundedPower_table (M : Nat → Nat → Nat) (m n fuel e i j : Nat) :
    boundedPower M m n fuel e i j =
      if i<n ∧ j<n then lookup (tablePower M m n e fuel) e i j else 0 := by
  unfold boundedPower
  split_ifs with h
  · exact (lookup_tablePower M m n e fuel (Nat.le_refl e) h.1 h.2).symm
  · rfl

def boundedEntry (M : Nat → Nat → Nat) (m n e i j : Nat) : Nat :=
  boundedPower M m n (Nat.log2 e+1) e i j

theorem boundedEntry_eq (M : Nat → Nat → Nat) (m n e i j : Nat) (hi : i<n) (hj : j<n) :
    boundedEntry M m n e i j = entry M m n e i j := by
  simp only [boundedEntry,boundedPower,hi,hj,and_self,ite_true,entry]

end RegisterAutomata.RawMod
