import RegisterAutomata.Wire.WireCompileMachine

namespace RegisterAutomata.WireAutomaton

def trivialMachine (a : Nat) : Machine :=
  ((1,0,0),[true],[(List.range a).map fun _ => [truthCode]])

theorem trivialMachine_primrec : Primrec trivialMachine := by
  have ht : Primrec (fun a : Nat => [(List.range a).map fun _ => [truthCode]]) :=
    Primrec.list_cons.comp (Primrec.list_map Primrec.list_range (Primrec.const [truthCode]))
      (Primrec.const [])
  exact (Primrec.const (1,0,0)).pair ((Primrec.const [true]).pair ht)

def checkerMachine (p : WireSpec × Nat) : Machine :=
  compileMachine (p.1,p.2,trivialMachine p.2)

theorem checkerMachine_primrec : Primrec checkerMachine :=
  compileMachine_primrec.comp
    (Primrec.fst.pair (Primrec.snd.pair (trivialMachine_primrec.comp Primrec.snd)))

def trivialAutomaton (a c : Nat) : Automaton a 1 0 c where
  initial := 0
  final := fun _ => true
  guard := fun _ _ _ => .truth

theorem trivialMachine_spec (a c : Nat) :
    trivialMachine a = encodeSource (trivialAutomaton a c) := by
  simp [trivialMachine,encodeSource,trivialAutomaton,encodeTable,List.ofFn_succ,
    PostfixGuard.compile,truthCode]

theorem checkerMachine_spec {a c s : Nat} (spec : Prefix.CoreSpec s c) :
    checkerMachine (specWire spec,a) = encodeMachine (Prefix.checker (a := a) spec) := by
  unfold checkerMachine
  rw [trivialMachine_spec a c]
  change compileMachine (compileInput spec (trivialAutomaton a c)) = _
  rw [compileMachine_spec]
  rfl

end RegisterAutomata.WireAutomaton
