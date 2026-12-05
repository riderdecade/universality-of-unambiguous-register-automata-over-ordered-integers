import RegisterAutomata.Wire.WireCompileTable

namespace RegisterAutomata.WireAutomaton

def finalEntry (v : CompileArgs × Nat) : Bool :=
  if v.2 < v.1.1.1 then false else v.1.2.2.2.1[v.2-v.1.1.1]?.getD false

theorem finalEntry_primrec : Primrec finalEntry := by
  have hs : Primrec (fun v : CompileArgs × Nat => v.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hm : Primrec (fun v : CompileArgs × Nat => v.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hf := Primrec.fst.comp (Primrec.snd.comp hm)
  exact Primrec.ite (Primrec.nat_lt.comp Primrec.snd hs) (Primrec.const false)
    (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp hf (Primrec.nat_sub.comp Primrec.snd hs)) (Primrec.const false))

def compileFinal (p : CompileArgs) : List Bool :=
  (List.range (compiledStates p)).map fun i => finalEntry (p,i)

theorem compileFinal_primrec : Primrec compileFinal :=
  Primrec.list_map (Primrec.list_range.comp compiledStates_primrec) finalEntry_primrec

def compileMachine (p : CompileArgs) : Machine :=
  ((compiledStates p,p.1.1+p.2.2.1.2.1,0),compileFinal p,compileTable p)

theorem compileMachine_primrec : Primrec compileMachine := by
  have hs : Primrec (fun p : CompileArgs => p.1.1) := Primrec.fst.comp Primrec.fst
  have hm : Primrec (fun p : CompileArgs => p.2.2) := Primrec.snd.comp Primrec.snd
  have hk := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp hm))
  exact (compiledStates_primrec.pair ((Primrec.nat_add.comp hs hk).pair (Primrec.const 0))).pair
    (compileFinal_primrec.pair compileTable_primrec)

theorem finalEntry_spec {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (p : Fin (s+q)) :
    finalEntry (compileInput spec A,p.val) = (Prefix.compile spec A).final p := by
  simp only [finalEntry,compileInput,specWire,encodeSource,Prefix.compile]
  by_cases hp : p.val < s
  · simp [hp]
  · have hi : p.val-s < q := by omega
    simp [hp,hi]

theorem compileFinal_spec {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) :
    compileFinal (compileInput spec A) = List.ofFn (Prefix.compile spec A).final := by
  unfold compileFinal
  change (List.range (s+q)).map _ = _
  rw [range_map_ofFn]
  congr 1
  funext p
  exact finalEntry_spec spec A p

theorem compileMachine_spec {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) :
    compileMachine (compileInput spec A) = encodeMachine (Prefix.compile spec A) := by
  change ((s+q,s+k,0),compileFinal (compileInput spec A),compileTable (compileInput spec A)) =
    ((s+q,s+k,0),List.ofFn (Prefix.compile spec A).final,encodeTable (Prefix.compile spec A))
  rw [compileFinal_spec,compileTable_spec]

end RegisterAutomata.WireAutomaton
