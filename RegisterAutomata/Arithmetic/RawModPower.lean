import RegisterAutomata.Arithmetic.RawModSum

namespace RegisterAutomata.RawMod

def power (M : Nat → Nat → Nat) (m n : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0,_,i,j => (if i=j then 1 else 0) % m
  | fuel+1,e,i,j =>
      if e=0 then (if i=j then 1 else 0) % m
      else
        let sq := fun x y => sum (fun z =>
          power M m n fuel (e/2) x z * power M m n fuel (e/2) z y) m n
        if e%2=0 then sq i j
        else sum (fun z => sq i z * (M z j % m)) m n

theorem power_cast (M : Nat → Nat → Nat) (m n fuel e : Nat) (i j : Fin n) :
    (power M m n fuel e i.val j.val : ZMod m) =
      MatrixEntry.powerEntry (fun x y : Fin n => (M x.val y.val : ZMod m)) fuel e i j := by
  induction fuel generalizing e i j with
  | zero => simp [power,MatrixEntry.powerEntry,Fin.ext_iff,ZMod.natCast_mod]
  | succ fuel ih =>
      by_cases hz : e=0
      · simp [power,MatrixEntry.powerEntry,hz,Fin.ext_iff,ZMod.natCast_mod]
      · have hs (x y : Fin n) :
            (sum (fun z => power M m n fuel (e/2) x.val z *
              power M m n fuel (e/2) z y.val) m n : ZMod m) =
            MatrixEntry.sumFin (fun z : Fin n =>
              MatrixEntry.powerEntry (fun u v : Fin n => (M u.val v.val : ZMod m)) fuel (e/2) x z *
              MatrixEntry.powerEntry (fun u v : Fin n => (M u.val v.val : ZMod m)) fuel (e/2) z y) := by
          rw [sum_cast]
          apply congrArg MatrixEntry.sumFin
          funext z
          rw [Nat.cast_mul,ih,ih]
        simp only [power,MatrixEntry.powerEntry,if_neg hz]
        split_ifs with he
        · exact hs i j
        · rw [sum_cast]
          apply congrArg MatrixEntry.sumFin
          funext z
          rw [Nat.cast_mul,hs,ZMod.natCast_mod]

theorem power_lt (M : Nat → Nat → Nat) {m : Nat} (hm : 0<m) (n fuel e i j : Nat) :
    power M m n fuel e i j < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
      unfold power
      split_ifs <;> exact Nat.mod_lt _ hm

def entry (M : Nat → Nat → Nat) (m n e i j : Nat) : Nat :=
  power M m n (Nat.log2 e+1) e i j

def matrix (M : Nat → Nat → Nat) (m n : Nat) : Matrix (Fin n) (Fin n) (ZMod m) :=
  fun i j => (M i.val j.val : ZMod m)

theorem entry_cast (M : Nat → Nat → Nat) (m n e : Nat) (i j : Fin n) :
    (entry M m n e i.val j.val : ZMod m) =
      (matrix M m n ^ e) i j := by
  rw [entry,power_cast]
  exact MatrixEntry.entry_eq (matrix M m n) e i j

theorem entry_lt (M : Nat → Nat → Nat) {m : Nat} (hm : 0<m) (n e i j : Nat) :
    entry M m n e i j < m := power_lt M hm n _ e i j

end RegisterAutomata.RawMod
