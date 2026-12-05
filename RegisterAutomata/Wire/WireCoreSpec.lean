import RegisterAutomata.Statement.Encoding
import RegisterAutomata.Wire.WireCompileMachine
import RegisterAutomata.Reduction.CorePrefixAdapter
import Mathlib.Algebra.BigOperators.Fin

namespace RegisterAutomata.WireAutomaton

def coreRadius (cs : List SignedConstant) : Nat := (cs.map Prod.snd).sum

theorem coreRadius_primrec : Primrec coreRadius := by
  have hstep : Primrec₂ (fun (_ : List Nat) (p : Nat × Nat) => p.1+p.2) :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hsum : Primrec (fun l : List Nat => l.sum) :=
    Primrec.list_foldr Primrec.id (Primrec.const 0) hstep
  exact hsum.comp (Primrec.list_map Primrec.id (Primrec.snd.comp Primrec.snd))

def constantAnchor (p : Nat × SignedConstant) : Nat :=
  bif p.2.1 then p.1-p.2.2 else p.1+p.2.2

theorem constantAnchor_primrec : Primrec constantAnchor :=
  Primrec.cond (Primrec.fst.comp Primrec.snd)
    (Primrec.nat_sub.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
    (Primrec.nat_add.comp Primrec.fst (Primrec.snd.comp Primrec.snd))

def coreWire (cs : List SignedConstant) : WireSpec :=
  (2*coreRadius cs+1,coreRadius cs,cs.map fun c => constantAnchor (coreRadius cs,c))

theorem coreWire_primrec : Primrec coreWire := by
  have hs := Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2) coreRadius_primrec) (Primrec.const 1)
  have ha : Primrec₂ (fun (cs : List SignedConstant) (c : SignedConstant) =>
      constantAnchor (coreRadius cs,c)) :=
    constantAnchor_primrec.comp ((coreRadius_primrec.comp Primrec.fst).pair Primrec.snd)
  exact hs.pair (coreRadius_primrec.pair (Primrec.list_map Primrec.id ha))

theorem coreRadius_spec (I : IntegerInput) :
    coreRadius (sourceConstants I) = I.coreRadius.toNat := by
  have h : (coreRadius (sourceConstants I) : Int) = I.coreRadius := by
    simp [coreRadius,sourceConstants,signedConstant,Function.comp_def,IntegerInput.coreRadius,
      List.sum_ofFn]
  exact_mod_cast congrArg Int.toNat h

theorem constantAnchor_spec (R : Nat) (z : Int) (hz : - (R : Int) ≤ z) :
    constantAnchor (R,signedConstant z) = (z+(R : Int)).toNat := by
  unfold constantAnchor signedConstant
  by_cases hn : z < 0
  · simp only [hn,decide_true,cond_true]
    have hneg : (z.natAbs : Int) = -z := by
      rw [Int.natCast_natAbs,abs_of_neg hn]
    omega
  · simp only [hn,decide_false,cond_false]
    have hpos : (z.natAbs : Int) = z := Int.natAbs_of_nonneg (by omega)
    omega

theorem coreWire_spec (I : IntegerInput) : coreWire (sourceConstants I) = specWire I.coreSpec := by
  have hr := coreRadius_spec I
  have hz : I.coreSpec.zeroAnchor.val = I.coreRadius.toNat := by
    simp [IntegerInput.coreSpec,IntegerInput.coreIndex]
  have hc : (sourceConstants I).map (fun c => constantAnchor (coreRadius (sourceConstants I),c)) =
      List.ofFn fun j => (I.coreSpec.constantAnchor j).val := by
    simp only [sourceConstants,List.map_ofFn,Function.comp_def]
    congr 1
    funext j
    change constantAnchor (coreRadius (sourceConstants I),signedConstant (I.constants j)) = _
    rw [hr,constantAnchor_spec _ _ (by
      rw [I.coreRadius_cast]
      exact (I.constants_in_core j).1)]
    rw [I.coreRadius_cast]
    rfl
  unfold coreWire specWire
  rw [hc,hr,hz]
  rfl

end RegisterAutomata.WireAutomaton
