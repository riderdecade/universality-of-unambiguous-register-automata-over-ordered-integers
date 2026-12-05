import RegisterAutomata.Compact.CompactWireEnvelope
import RegisterAutomata.Wire.WireCoreSpec

namespace RegisterAutomata.CompactWire
open WireAutomaton

def stateTags (v : StateArgs) : List Nat := (List.range v.1).map (stateDigit v)
def zeroTags (k z : Nat) : List Nat := (List.range k).map (fun _ => z+1)

theorem stateTags_primrec : Primrec stateTags :=
  Primrec.list_map (Primrec.list_range.comp Primrec.fst) stateDigit_primrec
theorem zeroTags_primrec : Primrec₂ zeroTags :=
  Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1))

def entryEnvironment (v : EntryArgs) : Environment :=
  let k := v.1.2.2.1.2.1
  let s := v.1.1.1
  ((k,s),letterTag s v.2.2.1,stateTags (k,s,v.2.1),stateTags (k,s,v.2.2.2),v.1.1.2.2)

def guardEntry (v : EntryArgs) : Program :=
  let k := v.1.2.2.1.2.1
  let s := v.1.1.1
  if v.2.1 = 0 then
    if v.2.2.1 = 0 ∧ v.2.2.2 ≠ 0 ∧
      stateControl (k,s,v.2.2.2) = v.1.2.2.1.2.2 ∧
      stateTags (k,s,v.2.2.2) = zeroTags k v.1.1.2.1
    then prefixCode k else falseCode
  else if v.2.2.1 ≠ 0 ∧ v.2.2.2 ≠ 0 then
    simulationCode (entryEnvironment v)
      (getGuard v.1.2.2.2.2 (stateControl (k,s,v.2.1))
        (letterSymbol s v.2.2.1) (stateControl (k,s,v.2.2.2)))
  else falseCode

theorem entryEnvironment_primrec : Primrec entryEnvironment := by
  have hp : Primrec (fun v : EntryArgs => v.1) := Primrec.fst
  have hs := Primrec.fst.comp (Primrec.fst.comp hp)
  have hc := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp hp))
  have hk := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hp))))
  have hu : Primrec (fun v : EntryArgs => v.2.1) := Primrec.fst.comp Primrec.snd
  have hx : Primrec (fun v : EntryArgs => v.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hv : Primrec (fun v : EntryArgs => v.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact (hk.pair hs).pair ((letterTag_primrec.comp hs hx).pair
    ((stateTags_primrec.comp (hk.pair (hs.pair hu))).pair
      ((stateTags_primrec.comp (hk.pair (hs.pair hv))).pair hc)))

theorem guardEntry_primrec : Primrec guardEntry := by
  have hp : Primrec (fun v : EntryArgs => v.1) := Primrec.fst
  have hs := Primrec.fst.comp (Primrec.fst.comp hp)
  have hz := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp hp))
  have hm := Primrec.snd.comp (Primrec.snd.comp hp)
  have hk := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp hm))
  have hq0 := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp hm))
  have htable := Primrec.snd.comp (Primrec.snd.comp hm)
  have hu : Primrec (fun v : EntryArgs => v.2.1) := Primrec.fst.comp Primrec.snd
  have hx : Primrec (fun v : EntryArgs => v.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hv : Primrec (fun v : EntryArgs => v.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hU := stateControl_primrec.comp (hk.pair (hs.pair hu))
  have hV := stateControl_primrec.comp (hk.pair (hs.pair hv))
  have hX := letterSymbol_primrec.comp hs hx
  have htags := stateTags_primrec.comp (hk.pair (hs.pair hv))
  have hzero := zeroTags_primrec.comp hk hz
  have hsource := getGuard_primrec.comp (htable.pair (hU.pair (hX.pair hV)))
  exact Primrec.ite (Primrec.eq.comp hu (Primrec.const 0))
    (Primrec.ite ((Primrec.eq.comp hx (Primrec.const 0)).and
      (((Primrec.eq.comp hv (Primrec.const 0)).not).and
        ((Primrec.eq.comp hV hq0).and (Primrec.eq.comp htags hzero))))
      (prefixCode_primrec.comp hk) (Primrec.const falseCode))
    (Primrec.ite (((Primrec.eq.comp hx (Primrec.const 0)).not).and
      ((Primrec.eq.comp hv (Primrec.const 0)).not))
      (simulationCode_primrec.comp entryEnvironment_primrec hsource) (Primrec.const falseCode))

theorem stateTags_spec {q k s : Nat} (p : Fin (Compact.simCount q k s+1))
    (d : Compact.SimData q k s) (h : Compact.executableStateData p = some d) :
    stateTags (k,s,p.val) = List.ofFn (fun i => (Compact.tagNumber (d.2 i)).val) := by
  unfold stateTags
  rw [range_map_ofFn]
  congr 1
  funext i
  exact ((state_decode p d h).2 i).symm

theorem initial_test {q k s : Nat} (p : Fin (Compact.simCount q k s+1))
    (d : Compact.SimData q k s) (h : Compact.executableStateData p = some d)
    (q0 : Fin q) (z : Fin s) :
    (stateControl (k,s,p.val) = q0.val ∧ stateTags (k,s,p.val) = zeroTags k z.val) ↔
      d = (q0,fun _ => Compact.Tag.core z) := by
  rw [← (state_decode p d h).1,stateTags_spec p d h]
  unfold zeroTags
  rw [range_map_ofFn]
  constructor
  · rintro ⟨hq,ht⟩
    apply Prod.ext (Fin.ext hq)
    funext i
    apply (Compact.tagEquiv s).injective
    apply Fin.ext
    have he := congrArg (fun l : List Nat => l[i.val]?) ht
    simpa [Compact.tagEquiv,Compact.tagNumber] using he
  · rintro rfl
    exact ⟨rfl,rfl⟩

theorem state_none {q k s : Nat} (p : Fin (Compact.simCount q k s+1)) :
    Compact.executableStateData p = none ↔ p.val = 0 := by
  induction p using Fin.cases <;> simp [Compact.executableStateData]
theorem letter_none {a s : Nat} (x : Fin (Compact.inputCount a s+1)) :
    Compact.executableLetterData x = none ↔ x.val = 0 := by
  induction x using Fin.cases <;> simp [Compact.executableLetterData]

theorem entryEnvironment_spec {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (p t : Fin (Compact.simCount q k s+1))
    (x : Fin (Compact.inputCount a s+1)) (u v : Compact.SimData q k s)
    (i : Compact.InputData a s) (hu : Compact.executableStateData p = some u)
    (hv : Compact.executableStateData t = some v) (hi : Compact.executableLetterData x = some i) :
    entryEnvironment (compileInput spec A,p.val,x.val,t.val) = environmentOf spec.constantAnchor i.2 u.2 v.2 := by
  unfold entryEnvironment
  change ((k,s),letterTag s x.val,stateTags (k,s,p.val),stateTags (k,s,t.val),_) = _
  rw [← (letter_decode x i hi).2,stateTags_spec p u hu,stateTags_spec t v hv]
  rfl

theorem guardEntry_spec {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (p t : Fin (Compact.simCount q k s+1))
    (x : Fin (Compact.inputCount a s+1)) :
    guardEntry (compileInput spec A,p.val,x.val,t.val) =
      PostfixGuard.compile PostfixGuard.slots ((Compact.executableCompile spec A).guard p x t) := by
  have hp := state_none p
  have ht := state_none t
  have hx := letter_none x
  cases hu : Compact.executableStateData p with
  | none =>
    have hp0 := hp.mp hu
    cases hi : Compact.executableLetterData x with
    | none =>
      have hx0 := hx.mp hi
      cases hv : Compact.executableStateData t with
      | none =>
        have ht0 := ht.mp hv
        simp [guardEntry,compileInput,specWire,encodeSource,hp0,hx0,ht0,
          Compact.executableCompile,hu,hi,hv,falseCode,negCode,truthCode,PostfixGuard.compile]
      | some v =>
        have htn : t.val ≠ 0 := by intro h; rw [ht.mpr h] at hv; contradiction
        simp only [guardEntry,compileInput,specWire,encodeSource,hp0,hx0,htn,ite_true,ne_eq,not_false_eq_true,true_and]
        simp only [initial_test t v hv A.initial spec.zeroAnchor]
        simp only [Compact.executableCompile,hu,hi,hv]
        split_ifs <;> first | exact prefixCode_spec k | rfl
    | some i =>
      have hxn : x.val ≠ 0 := by intro h; rw [hx.mpr h] at hi; contradiction
      simp [guardEntry,compileInput,specWire,encodeSource,hp0,hxn,
        Compact.executableCompile,hu,hi,falseCode,negCode,truthCode,PostfixGuard.compile]
  | some u =>
    have hpn : p.val ≠ 0 := by intro h; rw [hp.mpr h] at hu; contradiction
    cases hi : Compact.executableLetterData x with
    | none =>
      have hx0 := hx.mp hi
      simp [guardEntry,hpn,hx0,
        Compact.executableCompile,hu,hi,falseCode,negCode,truthCode,PostfixGuard.compile]
    | some i =>
      have hxn : x.val ≠ 0 := by intro h; rw [hx.mpr h] at hi; contradiction
      cases hv : Compact.executableStateData t with
      | none =>
        have ht0 := ht.mp hv
        simp [guardEntry,hpn,ht0,
          Compact.executableCompile,hu,hi,hv,falseCode,negCode,truthCode,PostfixGuard.compile]
      | some v =>
        have htn : t.val ≠ 0 := by intro h; rw [ht.mpr h] at hv; contradiction
        simp only [guardEntry,compileInput,specWire,encodeSource,hpn,hxn,htn,ite_false,ite_true,
          ne_eq,not_false_eq_true,and_self]
        rw [← (state_decode p u hu).1,← (state_decode t v hv).1,← (letter_decode x i hi).1]
        rw [getGuard_encodeTable A u.1 v.1 i.1]
        change simulationCode (entryEnvironment (compileInput spec A,p.val,x.val,t.val)) _ = _
        rw [entryEnvironment_spec spec A p t x u v i hu hv hi,simulationCode_spec]
        simp only [Compact.executableCompile,hu,hi,hv]

theorem arithmetic_guardEntry_spec {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (p t : Fin (q*(s+2)^k+1)) (x : Fin (a*(s+2)+1)) :
    guardEntry (compileInput spec A,p.val,x.val,t.val) =
      PostfixGuard.compile PostfixGuard.slots ((Compact.arithmeticCompile spec A).guard p x t) :=
  guardEntry_spec spec A (Compact.arithmeticControl q k s p) (Compact.arithmeticControl q k s t)
    (Compact.arithmeticLetter a s x)

end RegisterAutomata.CompactWire
