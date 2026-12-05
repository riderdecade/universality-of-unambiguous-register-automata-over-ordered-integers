import RegisterAutomata.Compact.CompactWireChecker

namespace RegisterAutomata.CompactWire
open WireAutomaton

abbrev CheckerArgs := WireSpec × Nat × Nat × Nat × Nat

def checkerEnabled (v : CheckerArgs) : Bool :=
  PostfixGuard.execute
    (values [] (denseLetterValue v.2.1 v.2.2.1)
      (denseValues (1,v.2.1,v.2.2.2.1)) (denseValues (1,v.2.1,v.2.2.2.2)),
     checkerGuard (v.1,denseControl (1,v.2.1,v.2.2.2.1),
       denseLetterSymbol v.2.1 v.2.2.1,denseControl (1,v.2.1,v.2.2.2.2)))

theorem checkerEnabled_primrec : Primrec checkerEnabled := by
  have hL : Primrec (fun v : CheckerArgs => v.2.1) := Primrec.fst.comp Primrec.snd
  have hx : Primrec (fun v : CheckerArgs => v.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hp : Primrec (fun v : CheckerArgs => v.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have ht : Primrec (fun v : CheckerArgs => v.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hP := (Primrec.const 1).pair (hL.pair hp)
  have hT := (Primrec.const 1).pair (hL.pair ht)
  have hv := values_primrec.comp ((Primrec.const []).pair
    ((denseLetterValue_primrec.comp hL hx).pair
      ((denseValues_primrec.comp hP).pair (denseValues_primrec.comp hT))))
  have hg := checkerGuard_primrec.comp (Primrec.fst.pair
    ((denseControl_primrec.comp hP).pair
      ((denseLetterSymbol_primrec.comp hL hx).pair (denseControl_primrec.comp hT))))
  exact PostfixGuard.execute_primrec.comp (hv.pair hg)

theorem checkerEnabled_spec {a c s L : Nat} (spec : Prefix.CoreSpec s c)
    (p t : Fin (2*(L+1)^1)) (x : Fin ((a*(s+2)+1)*L)) :
    checkerEnabled (specWire spec,L,x.val,p.val,t.val) =
      FiniteMatrixRuns.checkedStep (Compact.arithmeticCompile spec (Compact.trivialAutomaton a c))
        (DenseFinite.constants (DenseMatrix.representatives L))
        (DenseIndex.configurationEquiv 2 1 L p)
        (mapLetter DenseFinite.real (DenseStream.letterEquiv (a*(s+2)+1) L x))
        (DenseIndex.configurationEquiv 2 1 L t) := by
  have he := enabledEntry_spec spec (Compact.trivialAutomaton a c) p t x
  apply Eq.trans (b := enabledEntry (compileInput spec (Compact.trivialAutomaton a c),
    L,x.val,p.val,t.val)) ?_ he
  unfold checkerEnabled enabledEntry
  change PostfixGuard.execute (_,checkerGuard (specWire spec,denseControl (1,L,p.val),
    denseLetterSymbol L x.val,denseControl (1,L,t.val))) =
    PostfixGuard.execute (_,guardEntry (compileInput spec (Compact.trivialAutomaton a c),
      denseControl (1,L,p.val),denseLetterSymbol L x.val,denseControl (1,L,t.val)))
  rw [denseControl_spec p,denseControl_spec t,denseLetterSymbol_spec x,
    checkerGuard_spec,arithmetic_guardEntry_spec]
  rfl

end RegisterAutomata.CompactWire
