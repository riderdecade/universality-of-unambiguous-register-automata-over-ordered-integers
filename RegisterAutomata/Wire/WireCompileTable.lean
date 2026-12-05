import RegisterAutomata.Wire.WireCompileEntry

namespace RegisterAutomata.WireAutomaton

def compiledStates (p : CompileArgs) : Nat := p.1.1 + p.2.2.1.1

theorem compiledStates_primrec : Primrec compiledStates :=
  Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst)
    (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd))))

def compileRow (v : CompileArgs × Nat × Nat) : List Program :=
  (List.range (compiledStates v.1)).map fun t => guardEntry (v.1,v.2.1,v.2.2,t)

theorem compileRow_primrec : Primrec compileRow := by
  have hf : Primrec₂ (fun (v : CompileArgs × Nat × Nat) (t : Nat) =>
      guardEntry (v.1,v.2.1,v.2.2,t)) :=
    guardEntry_primrec.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
        ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)))
  exact Primrec.list_map (Primrec.list_range.comp (compiledStates_primrec.comp Primrec.fst)) hf

def compilePlane (v : CompileArgs × Nat) : List (List Program) :=
  (List.range (v.1.2.1+1)).map fun x => compileRow (v.1,v.2,x)

theorem compilePlane_primrec : Primrec compilePlane := by
  have ha : Primrec (fun v : CompileArgs × Nat => v.1.2.1+1) :=
    Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 1)
  have hf : Primrec₂ (fun (v : CompileArgs × Nat) (x : Nat) => compileRow (v.1,v.2,x)) :=
    compileRow_primrec.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  exact Primrec.list_map (Primrec.list_range.comp ha) hf

def compileTable (p : CompileArgs) : Table :=
  (List.range (compiledStates p)).map fun s => compilePlane (p,s)

theorem compileTable_primrec : Primrec compileTable :=
  Primrec.list_map (Primrec.list_range.comp compiledStates_primrec) compilePlane_primrec

theorem compileRow_spec {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (p : Fin (s+q)) (x : Fin (a+1)) :
    compileRow (compileInput spec A,p.val,x.val) =
      List.ofFn fun t => PostfixGuard.compile PostfixGuard.slots
        ((Prefix.compile spec A).guard p x t) := by
  unfold compileRow
  change (List.range (s+q)).map _ = _
  rw [range_map_ofFn]
  congr 1
  funext t
  exact guardEntry_spec spec A p t x

theorem compilePlane_spec {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (p : Fin (s+q)) :
    compilePlane (compileInput spec A,p.val) =
      List.ofFn fun x => List.ofFn fun t => PostfixGuard.compile PostfixGuard.slots
        ((Prefix.compile spec A).guard p x t) := by
  unfold compilePlane
  change (List.range (a+1)).map _ = _
  rw [range_map_ofFn]
  congr 1
  funext x
  exact compileRow_spec spec A p x

theorem compileTable_spec {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) :
    compileTable (compileInput spec A) = encodeTable (Prefix.compile spec A) := by
  unfold compileTable encodeTable
  change (List.range (s+q)).map _ = _
  rw [range_map_ofFn]
  congr 1
  funext p
  exact compilePlane_spec spec A p

end RegisterAutomata.WireAutomaton
