import RegisterAutomata.Bottom.BottomWireEntry

namespace RegisterAutomata.BottomWire
open WireAutomaton

def row (v : IntegerWire × Nat × Nat) : List Program :=
  (List.range (states v.1)).map fun t => guardEntry (v.1,v.2.1,v.2.2,t)

def plane (v : IntegerWire × Nat) : List (List Program) :=
  (List.range v.1.2.1).map fun x => row (v.1,v.2,x)

def table (p : IntegerWire) : Table := (List.range (states p)).map fun s => plane (p,s)

def finalEntry (v : IntegerWire × Nat) : Bool :=
  v.1.2.2.2.1[stateControl v.1.2.2.1.2.1 v.2]?.getD false

def finals (p : IntegerWire) : List Bool := (List.range (states p)).map fun s => finalEntry (p,s)

def machine (p : IntegerWire) : Machine :=
  ((states p,p.2.2.1.2.1,initialControl p.2.2.1.2.1 p.2.2.1.2.2),finals p,table p)

/-- Finite-table compiler, used only for computability. No low-space claim is made. -/
def compileWire (p : IntegerWire) : IntegerWire :=
  (p.1++[signedConstant 0],p.2.1,machine p)

theorem row_primrec : Primrec row := by
  have hf : Primrec₂ (fun (v : IntegerWire × Nat × Nat) (t : Nat) =>
      guardEntry (v.1,v.2.1,v.2.2,t)) :=
    guardEntry_primrec.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
        ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)))
  exact Primrec.list_map (Primrec.list_range.comp (states_primrec.comp Primrec.fst)) hf

theorem plane_primrec : Primrec plane := by
  have ha : Primrec (fun v : IntegerWire × Nat => v.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hf : Primrec₂ (fun (v : IntegerWire × Nat) (x : Nat) => row (v.1,v.2,x)) :=
    row_primrec.comp ((Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  exact Primrec.list_map (Primrec.list_range.comp ha) hf

theorem table_primrec : Primrec table :=
  Primrec.list_map (Primrec.list_range.comp states_primrec) plane_primrec

theorem finalEntry_primrec : Primrec finalEntry := by
  have hm : Primrec (fun v : IntegerWire × Nat => v.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hk := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp hm))
  have hf := Primrec.fst.comp (Primrec.snd.comp hm)
  exact Primrec.option_getD.comp (Primrec.list_getElem?.comp hf
    (stateControl_primrec.comp hk Primrec.snd)) (Primrec.const false)

theorem finals_primrec : Primrec finals :=
  Primrec.list_map (Primrec.list_range.comp states_primrec) finalEntry_primrec

theorem machine_primrec : Primrec machine := by
  have hm : Primrec (fun p : IntegerWire => p.2.2) := Primrec.snd.comp Primrec.snd
  have hd := Primrec.fst.comp hm
  have hk := Primrec.fst.comp (Primrec.snd.comp hd)
  have hi := Primrec.snd.comp (Primrec.snd.comp hd)
  exact (states_primrec.pair (hk.pair (initialControl_primrec.comp hk hi))).pair
    (finals_primrec.pair table_primrec)

theorem compileWire_primrec : Primrec compileWire :=
  (Primrec.list_append.comp Primrec.fst (Primrec.const [signedConstant 0])).pair
    ((Primrec.fst.comp Primrec.snd).pair machine_primrec)

theorem row_spec (I : BottomInteger.Input) (s : Fin (I.controlSize*2^I.registerCount))
    (x : Fin I.alphabetSize) :
    row (sourceWire I,s.val,x.val) = List.ofFn fun t =>
      PostfixGuard.compile PostfixGuard.slots (I.toInteger.automaton.guard s x t) := by
  unfold row
  change (List.range (I.controlSize*2^I.registerCount)).map _ = _
  rw [range_map_ofFn]
  congr 1
  funext t
  exact guardEntry_spec I s t x

theorem plane_spec (I : BottomInteger.Input) (s : Fin (I.controlSize*2^I.registerCount)) :
    plane (sourceWire I,s.val) = List.ofFn fun x => List.ofFn fun t =>
      PostfixGuard.compile PostfixGuard.slots (I.toInteger.automaton.guard s x t) := by
  unfold plane
  change (List.range I.alphabetSize).map _ = _
  rw [range_map_ofFn]
  congr 1
  funext x
  exact row_spec I s x

theorem table_spec (I : BottomInteger.Input) :
    table (sourceWire I) = encodeTable I.toInteger.automaton := by
  unfold table encodeTable
  change (List.range (I.controlSize*2^I.registerCount)).map _ = _
  rw [range_map_ofFn]
  congr 1
  funext s
  exact plane_spec I s

theorem finalEntry_spec (I : BottomInteger.Input) (s : Fin (I.controlSize*2^I.registerCount)) :
    finalEntry (sourceWire I,s.val) = I.toInteger.automaton.final s := by
  unfold finalEntry sourceWire
  simp only [encodeSource]
  rw [← stateControl_spec s]
  simp only [List.getElem?_ofFn,Fin.isLt,dif_pos,Option.getD_some]
  rfl

theorem finals_spec (I : BottomInteger.Input) :
    finals (sourceWire I) = List.ofFn I.toInteger.automaton.final := by
  unfold finals
  change (List.range (I.controlSize*2^I.registerCount)).map _ = _
  rw [range_map_ofFn]
  congr 1
  funext s
  exact finalEntry_spec I s

theorem machine_spec (I : BottomInteger.Input) :
    machine (sourceWire I) = encodeSource I.toInteger.automaton := by
  change ((I.controlSize*2^I.registerCount,I.registerCount,initialControl I.registerCount I.automaton.initial.val),
    finals (sourceWire I),table (sourceWire I)) = _
  rw [finals_spec,table_spec,initialControl_spec]
  rfl

theorem compileWire_spec (I : BottomInteger.Input) :
    compileWire (sourceWire I) = integerWire I.toInteger := by
  unfold compileWire
  rw [machine_spec]
  congr 1
  change (List.ofFn fun j => signedConstant (I.constants j)) ++ [signedConstant 0] =
    List.ofFn (fun j : Fin (I.namedConstantCount+1) =>
      signedConstant (Fin.snoc (α := fun _ : Fin (I.namedConstantCount+1) => Int) I.constants (0 : Int) j))
  rw [List.ofFn_succ']
  simp

end RegisterAutomata.BottomWire
