import RegisterAutomata.Bottom.BottomExecutableDecision
import RegisterAutomata.Compact.CompactWireDecisionComputable

namespace RegisterAutomata.BottomWire
open WireAutomaton
open scoped BigOperators

def stateControl (k p : Nat) : Nat := p / 2^k
def stateMask (k p i : Nat) : Bool := (p % 2^k / 2^i % 2) == 1
def maskList (k p : Nat) : List Bool := (List.range k).map (stateMask k p)
def initialControl (k q0 : Nat) : Nat := ((List.range k).map (fun i => 2^i)).sum + 2^k*q0

theorem stateControl_primrec : Primrec₂ stateControl :=
  Primrec.nat_div.comp Primrec.snd (BoundComputable.nat_pow_primrec.comp (Primrec.const 2) Primrec.fst)

theorem stateMask_primrec : Primrec (fun p : Nat × Nat × Nat => stateMask p.1 p.2.1 p.2.2) :=
  (Primrec.eq.comp
    (Primrec.nat_mod.comp
      (Primrec.nat_div.comp
        (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.snd)
          (BoundComputable.nat_pow_primrec.comp (Primrec.const 2) Primrec.fst))
        (BoundComputable.nat_pow_primrec.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)))
      (Primrec.const 2)) (Primrec.const 1)).decide

theorem maskList_primrec : Primrec₂ maskList :=
  Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (stateMask_primrec.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))

theorem initialControl_primrec : Primrec₂ initialControl :=
  Primrec.nat_add.comp
    (budget_sum_primrec.comp (Primrec.list_map (Primrec.list_range.comp Primrec.fst)
      (BoundComputable.nat_pow_primrec.comp (Primrec.const 2) Primrec.snd)))
    (Primrec.nat_mul.comp (BoundComputable.nat_pow_primrec.comp (Primrec.const 2) Primrec.fst) Primrec.snd)

theorem stateControl_spec {q k : Nat} (p : Fin (q*2^k)) :
    ((BottomInteger.executableCodec q k).symm p).1.val = stateControl k p.val := rfl

theorem stateMask_spec {q k : Nat} (p : Fin (q*2^k)) (i : Fin k) :
    ((BottomInteger.executableCodec q k).symm p).2 i = stateMask k p.val i.val := rfl

theorem maskList_spec {q k : Nat} (p : Fin (q*2^k)) :
    maskList k p.val = List.ofFn ((BottomInteger.executableCodec q k).symm p).2 := by
  unfold maskList
  rw [range_map_ofFn]
  rfl

theorem initialControl_spec {q k : Nat} (q0 : Fin q) :
    initialControl k q0.val = (BottomInteger.executableCodec q k (q0,fun _ => true)).val := by
  change ((List.range k).map (fun i => 2^i)).sum + 2^k*q0.val =
    (∑ i : Fin k, (1 : Nat)*2^i.val) + 2^k*q0.val
  rw [range_map_ofFn,List.sum_ofFn]
  simp only [one_mul]

end RegisterAutomata.BottomWire
