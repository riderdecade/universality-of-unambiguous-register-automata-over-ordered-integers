import RegisterAutomata.Statement.Encoding
import RegisterAutomata.Dense.PostfixDense
import RegisterAutomata.Wire.WireReachability

namespace RegisterAutomata.WireAutomaton

abbrev Cfg := Nat × List Nat
abbrev Letter := Nat × Nat
abbrev Parameters := Table × List Nat
abbrev TransitionArgs := Parameters × Letter × Cfg × Cfg

def getGuard (table : Table) (s a t : Nat) : Program :=
  (((table[s]?.getD [])[a]?.getD [])[t]?.getD [])

def values (constants : List Nat) (input : Nat) (old new : List Nat) : List Nat :=
  [input] ++ old ++ new ++ constants

def enabled (p : TransitionArgs) : Bool :=
  PostfixGuard.execute
    (values p.1.2 p.2.1.2 p.2.2.1.2 p.2.2.2.2,
     getGuard p.1.1 p.2.2.1.1 p.2.1.1 p.2.2.2.1)

def oneEdge (p : TransitionArgs) : WireReachability.Edges :=
  bif enabled p then [(Encodable.encode p.2.2.1, Encodable.encode p.2.2.2)] else []

def pairs (states : List Cfg) : List (Cfg × Cfg) :=
  states.flatMap fun s => states.map fun t => (s,t)

abbrev EdgesArgs := Parameters × Letter × List Cfg

def edges (p : EdgesArgs) : WireReachability.Edges :=
  (pairs p.2.2).flatMap fun st => oneEdge (p.1, p.2.1, st)

def finalCodes (final : List Bool) (states : List Cfg) : List Nat :=
  states.flatMap fun s => bif final[s.1]?.getD false then [Encodable.encode s] else []

abbrev RunArgs := Parameters × List Bool × Cfg × List Cfg × List Letter

/-- A single first-order program, uniform in the automaton table and finite state pool. -/
def runCheck (p : RunArgs) : Bool :=
  WireReachability.accepts
    (p.2.2.2.2.map fun x => edges (p.1, x, p.2.2.2.1))
    (Encodable.encode p.2.2.1) (finalCodes p.2.1 p.2.2.2.1)

theorem getGuard_primrec : Primrec (fun p : Table × Nat × Nat × Nat =>
    getGuard p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hrow : Primrec (fun p : Table × Nat × Nat × Nat => p.1[p.2.1]?.getD []) :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.const [])
  have hcol := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp hrow (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.const [])
  exact Primrec.option_getD.comp
    (Primrec.list_getElem?.comp hcol (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.const [])

theorem values_primrec : Primrec (fun p : List Nat × Nat × List Nat × List Nat =>
    values p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  exact Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const []))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) Primrec.fst

theorem enabled_primrec : Primrec enabled := by
  have hp : Primrec (fun p : TransitionArgs => p.1) := Primrec.fst
  have hx : Primrec (fun p : TransitionArgs => p.2.1) := Primrec.fst.comp Primrec.snd
  have hs : Primrec (fun p : TransitionArgs => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ht : Primrec (fun p : TransitionArgs => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hv := values_primrec.comp ((Primrec.snd.comp hp).pair
    ((Primrec.snd.comp hx).pair ((Primrec.snd.comp hs).pair (Primrec.snd.comp ht))))
  have hg := getGuard_primrec.comp ((Primrec.fst.comp hp).pair
    ((Primrec.fst.comp hs).pair ((Primrec.fst.comp hx).pair (Primrec.fst.comp ht))))
  exact PostfixGuard.execute_primrec.comp (hv.pair hg)

theorem oneEdge_primrec : Primrec oneEdge := by
  apply Primrec.cond enabled_primrec
  · exact Primrec.list_cons.comp
      ((Primrec.encode.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
       (Primrec.encode.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.const [])
  · exact Primrec.const []

theorem pairs_primrec : Primrec pairs := by
  have hm : Primrec₂ (fun (states : List Cfg) (s : Cfg) => states.map fun t => (s,t)) :=
    Primrec.list_map Primrec.fst ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  exact Primrec.list_flatMap Primrec.id hm

theorem edges_primrec : Primrec edges := by
  have hp : Primrec (fun p : EdgesArgs => p.1) := Primrec.fst
  have hx : Primrec (fun p : EdgesArgs => p.2.1) := Primrec.fst.comp Primrec.snd
  have hs : Primrec (fun p : EdgesArgs => p.2.2) := Primrec.snd.comp Primrec.snd
  have hf : Primrec₂ (fun (p : EdgesArgs) (st : Cfg × Cfg) => oneEdge (p.1,p.2.1,st)) :=
    oneEdge_primrec.comp ((hp.comp Primrec.fst).pair ((hx.comp Primrec.fst).pair Primrec.snd))
  exact Primrec.list_flatMap (pairs_primrec.comp hs) hf

theorem finalCodes_primrec : Primrec₂ finalCodes := by
  have hf : Primrec₂ (fun (p : List Bool × List Cfg) (s : Cfg) =>
      bif p.1[s.1]?.getD false then [Encodable.encode s] else []) := by
    apply Primrec.cond
      (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.fst.comp Primrec.snd)) (Primrec.const false))
    · exact Primrec.list_cons.comp (Primrec.encode.comp Primrec.snd) (Primrec.const [])
    · exact Primrec.const []
  exact Primrec.list_flatMap Primrec.snd hf

theorem runCheck_primrec : Primrec runCheck := by
  have hp : Primrec (fun p : RunArgs => p.1) := Primrec.fst
  have hf : Primrec (fun p : RunArgs => p.2.1) := Primrec.fst.comp Primrec.snd
  have hi : Primrec (fun p : RunArgs => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hs : Primrec (fun p : RunArgs => p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hw : Primrec (fun p : RunArgs => p.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hstep : Primrec₂ (fun (p : RunArgs) (x : Letter) => edges (p.1,x,p.2.2.2.1)) :=
    edges_primrec.comp ((hp.comp Primrec.fst).pair (Primrec.snd.pair (hs.comp Primrec.fst)))
  exact WireReachability.accepts_primrec.comp
    ((Primrec.list_map hw hstep).pair
      ((Primrec.encode.comp hi).pair (finalCodes_primrec.comp hf hs)))

theorem runCheck_computable : Computable runCheck := runCheck_primrec.to_comp

end RegisterAutomata.WireAutomaton
