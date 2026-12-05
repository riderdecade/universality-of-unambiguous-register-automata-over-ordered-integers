import RegisterAutomata.Compact.CompactWireEntry

namespace RegisterAutomata.CompactWire
open WireAutomaton

def alphabetSize (v : CompileArgs) : Nat := v.2.1*(v.1.1+2)+1
def controlSize (v : CompileArgs) : Nat := v.2.2.1.1*(v.1.1+2)^v.2.2.1.2.1+1
def registerCount (v : CompileArgs) : Nat := v.2.2.1.2.1+1
def initialControl (_ : CompileArgs) : Nat := 0
def finalEntry (v : CompileArgs × Nat) : Bool :=
  if v.2 = 0 then false
  else v.1.2.2.2.1[stateControl (v.1.2.2.1.2.1,v.1.1.1,v.2)]?.getD false

theorem alphabetSize_primrec : Primrec alphabetSize :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 2)))
    (Primrec.const 1)

theorem controlSize_primrec : Primrec controlSize := by
  have hm : Primrec (fun v : CompileArgs => v.2.2) := Primrec.snd.comp Primrec.snd
  have hq := Primrec.fst.comp (Primrec.fst.comp hm)
  have hk := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp hm))
  have hs : Primrec (fun v : CompileArgs => v.1.1+2) :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 2)
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp hq (nat_pow_primrec.comp hs hk)) (Primrec.const 1)

theorem registerCount_primrec : Primrec registerCount :=
  Primrec.nat_add.comp
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
    (Primrec.const 1)

theorem initialControl_primrec : Primrec initialControl := Primrec.const 0

theorem finalEntry_primrec : Primrec finalEntry := by
  have hm : Primrec (fun v : CompileArgs × Nat => v.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hk := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp hm))
  have hs : Primrec (fun v : CompileArgs × Nat => v.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hf := Primrec.fst.comp (Primrec.snd.comp hm)
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const false)
    (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp hf (stateControl_primrec.comp (hk.pair (hs.pair Primrec.snd))))
      (Primrec.const false))

theorem dimensions_spec {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) :
    (alphabetSize (compileInput spec A),controlSize (compileInput spec A),
      registerCount (compileInput spec A),initialControl (compileInput spec A)) =
    (a*(s+2)+1,q*(s+2)^k+1,k+1,(Compact.arithmeticCompile spec A).initial.val) := rfl

theorem finalEntry_spec {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (p : Fin (q*(s+2)^k+1)) :
    finalEntry (compileInput spec A,p.val) = (Compact.arithmeticCompile spec A).final p := by
  let p' := Compact.arithmeticControl q k s p
  have hp := state_none p'
  cases hd : Compact.executableStateData p' with
  | none =>
      have hz : p.val = 0 := hp.mp hd
      simp [finalEntry,hz,Compact.arithmeticCompile,Compact.executableCompile,hd,p']
  | some d =>
      have hn : p.val ≠ 0 := by intro h; rw [hp.mpr h] at hd; contradiction
      have he := (state_decode p' d hd).1
      change d.1.val = stateControl (k,s,p.val) at he
      simp only [finalEntry,compileInput,specWire,encodeSource,hn,ite_false]
      rw [← he]
      simp [Compact.arithmeticCompile,Compact.executableCompile,hd,p']

end RegisterAutomata.CompactWire
