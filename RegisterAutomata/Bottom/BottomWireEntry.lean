import RegisterAutomata.Bottom.BottomWireGuard

namespace RegisterAutomata.BottomWire
open WireAutomaton

def sourceWire (I : BottomInteger.Input) : IntegerWire :=
  (List.ofFn fun j => signedConstant (I.constants j),I.alphabetSize,encodeSource I.automaton)

def states (p : IntegerWire) : Nat := p.2.2.1.1 * 2^p.2.2.1.2.1

def guardEntry (v : IntegerWire × Nat × Nat × Nat) : Program :=
  let p := v.1
  let k := p.2.2.1.2.1
  let os := maskList k v.2.1
  let ns := maskList k v.2.2.2
  andCode (canonicalCode ((k,p.1.length),os,false))
    (andCode (canonicalCode ((k,p.1.length),ns,true))
      (translate (k,os,ns)
        (getGuard p.2.2.2.2 (stateControl k v.2.1) v.2.2.1 (stateControl k v.2.2.2))))

theorem states_primrec : Primrec states := by
  have hm : Primrec (fun p : IntegerWire => p.2.2) := Primrec.snd.comp Primrec.snd
  have hd := Primrec.fst.comp hm
  exact Primrec.nat_mul.comp (Primrec.fst.comp hd)
    (BoundComputable.nat_pow_primrec.comp (Primrec.const 2) (Primrec.fst.comp (Primrec.snd.comp hd)))

theorem guardEntry_primrec : Primrec guardEntry := by
  have hp : Primrec (fun v : IntegerWire × Nat × Nat × Nat => v.1) := Primrec.fst
  have hm := Primrec.snd.comp (Primrec.snd.comp hp)
  have hk := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp hm))
  have hz := Primrec.list_length.comp (Primrec.fst.comp hp)
  have hs : Primrec (fun v : IntegerWire × Nat × Nat × Nat => v.2.1) := Primrec.fst.comp Primrec.snd
  have hx : Primrec (fun v : IntegerWire × Nat × Nat × Nat => v.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ht : Primrec (fun v : IntegerWire × Nat × Nat × Nat => v.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have ho := maskList_primrec.comp hk hs
  have hn := maskList_primrec.comp hk ht
  have hc0 := canonicalCode_primrec.comp ((hk.pair hz).pair (ho.pair (Primrec.const false)))
  have hc1 := canonicalCode_primrec.comp ((hk.pair hz).pair (hn.pair (Primrec.const true)))
  have hg := getGuard_primrec.comp ((Primrec.snd.comp (Primrec.snd.comp hm)).pair
    ((stateControl_primrec.comp hk hs).pair (hx.pair (stateControl_primrec.comp hk ht))))
  exact andCode_primrec.comp hc0 (andCode_primrec.comp hc1
    (translate_primrec.comp (hk.pair (ho.pair hn)) hg))

theorem guardEntry_spec (I : BottomInteger.Input)
    (s t : Fin (I.controlSize*2^I.registerCount)) (x : Fin I.alphabetSize) :
    guardEntry (sourceWire I,s.val,x.val,t.val) =
      PostfixGuard.compile PostfixGuard.slots (I.toInteger.automaton.guard s x t) := by
  change guardEntry (sourceWire I,s.val,x.val,t.val) = PostfixGuard.compile PostfixGuard.slots
    ((BottomInteger.executableCompile (AppendConstant.automaton I.automaton) (Fin.last I.namedConstantCount)).guard s x t)
  unfold guardEntry sourceWire
  simp only [List.length_ofFn,encodeSource]
  rw [maskList_spec,maskList_spec]
  rw [← stateControl_spec s, ← stateControl_spec t]
  simp only [getGuard,encodeTable,List.getElem?_ofFn,Fin.isLt,dif_pos,Option.getD_some]
  have h0 := canonicalCode_spec ((BottomInteger.executableCodec I.controlSize I.registerCount).symm s).2 false (Fin.last I.namedConstantCount)
  have h1 := canonicalCode_spec ((BottomInteger.executableCodec I.controlSize I.registerCount).symm t).2 true (Fin.last I.namedConstantCount)
  simp only [Fin.val_last] at h0 h1
  rw [h0,h1]
  have he := translate_spec ((BottomInteger.executableCodec I.controlSize I.registerCount).symm s).2
    ((BottomInteger.executableCodec I.controlSize I.registerCount).symm t).2
    (AppendConstant.guard (I.automaton.guard
      ((BottomInteger.executableCodec I.controlSize I.registerCount).symm s).1 x
      ((BottomInteger.executableCodec I.controlSize I.registerCount).symm t).1))
  rw [append_guard_code] at he
  rw [show (I.registerCount,List.ofFn ((BottomInteger.executableCodec I.controlSize I.registerCount).symm s).2,
    List.ofFn ((BottomInteger.executableCodec I.controlSize I.registerCount).symm t).2) =
      environmentOf ((BottomInteger.executableCodec I.controlSize I.registerCount).symm s).2
        ((BottomInteger.executableCodec I.controlSize I.registerCount).symm t).2 from rfl, he]
  rfl

end RegisterAutomata.BottomWire
