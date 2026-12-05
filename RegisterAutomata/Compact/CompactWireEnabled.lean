import RegisterAutomata.Compact.CompactWireDense

namespace RegisterAutomata.CompactWire
open WireAutomaton
attribute [local instance] Dense.valueLT

/-- Source compile arguments, representative bound, letter index, old/new configuration indices. -/
abbrev EnabledArgs := CompileArgs × Nat × Nat × Nat × Nat

def enabledEntry (v : EnabledArgs) : Bool :=
  let k := registerCount v.1
  let L := v.2.1
  let x := v.2.2.1
  let p := v.2.2.2.1
  let t := v.2.2.2.2
  PostfixGuard.execute
    (values [] (denseLetterValue L x) (denseValues (k,L,p)) (denseValues (k,L,t)),
     guardEntry (v.1,denseControl (k,L,p),denseLetterSymbol L x,denseControl (k,L,t)))

theorem enabledEntry_primrec : Primrec enabledEntry := by
  have ha : Primrec (fun v : EnabledArgs => v.1) := Primrec.fst
  have hL : Primrec (fun v : EnabledArgs => v.2.1) := Primrec.fst.comp Primrec.snd
  have hx : Primrec (fun v : EnabledArgs => v.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hp : Primrec (fun v : EnabledArgs => v.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have ht : Primrec (fun v : EnabledArgs => v.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hk := registerCount_primrec.comp ha
  have hP := hk.pair (hL.pair hp)
  have hT := hk.pair (hL.pair ht)
  have hv := values_primrec.comp ((Primrec.const []).pair
    ((denseLetterValue_primrec.comp hL hx).pair
      ((denseValues_primrec.comp hP).pair (denseValues_primrec.comp hT))))
  have hg := guardEntry_primrec.comp (ha.pair
    ((denseControl_primrec.comp hP).pair
      ((denseLetterSymbol_primrec.comp hL hx).pair (denseControl_primrec.comp hT))))
  exact PostfixGuard.execute_primrec.comp (hv.pair hg)

theorem enabledEntry_spec {a q k c s L : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c)
    (p t : Fin ((q*(s+2)^k+1)*(L+1)^(k+1))) (x : Fin ((a*(s+2)+1)*L)) :
    enabledEntry (compileInput spec A,L,x.val,p.val,t.val) =
      FiniteMatrixRuns.checkedStep (Compact.arithmeticCompile spec A)
        (DenseFinite.constants (DenseMatrix.representatives L))
        (DenseIndex.configurationEquiv (q*(s+2)^k+1) (k+1) L p)
        (mapLetter DenseFinite.real (DenseStream.letterEquiv (a*(s+2)+1) L x))
        (DenseIndex.configurationEquiv (q*(s+2)^k+1) (k+1) L t) := by
  let u := DenseIndex.configurationEquiv (q*(s+2)^k+1) (k+1) L p
  let v := DenseIndex.configurationEquiv (q*(s+2)^k+1) (k+1) L t
  let y := DenseStream.letterEquiv (a*(s+2)+1) L x
  have hOld : PostfixGuard.rankValue ∘ (fun i : Fin (k+1) => denseDigit (k+1,L,p.val) i.val) =
      Subtype.val ∘ u.2 := funext (fun i => denseDigit_spec p i)
  have hNew : PostfixGuard.rankValue ∘ (fun i : Fin (k+1) => denseDigit (k+1,L,t.val) i.val) =
      Subtype.val ∘ v.2 := funext (fun i => denseDigit_spec t i)
  have hInput : PostfixGuard.rankValue (denseLetterValue L x.val) = some y.2.val :=
    denseLetterValue_spec x
  unfold enabledEntry
  change PostfixGuard.execute
    (values [] (denseLetterValue L x.val) (denseValues (k+1,L,p.val)) (denseValues (k+1,L,t.val)),
      guardEntry (compileInput spec A,denseControl (k+1,L,p.val),denseLetterSymbol L x.val,
        denseControl (k+1,L,t.val))) = _
  rw [denseControl_spec p,denseControl_spec t,denseLetterSymbol_spec x,
    arithmetic_guardEntry_spec]
  unfold denseValues
  rw [range_map_ofFn,range_map_ofFn]
  change PostfixGuard.execute
    (PostfixGuard.layout (Fin.elim0 : Fin 0 → Nat) (denseLetterValue L x.val)
      (fun i : Fin (k+1) => denseDigit (k+1,L,p.val) i.val)
      (fun i : Fin (k+1) => denseDigit (k+1,L,t.val) i.val),
      PostfixGuard.compile PostfixGuard.slots ((Compact.arithmeticCompile spec A).guard u.1 y.1 v.1)) = _
  rw [PostfixGuard.execute_dense,hOld,hNew,hInput]
  apply Bool.eq_iff_iff.mpr
  rw [Guard.check_eq_true_iff,FiniteMatrixRuns.checkedStep,Guard.check_eq_true_iff]
  have hc : PostfixGuard.rankValue ∘ (Fin.elim0 : Fin 0 → Nat) =
      Subtype.val ∘ DenseFinite.constants (DenseMatrix.representatives L) :=
    funext (fun i => Fin.elim0 i)
  rw [hc]
  exact (Guard.eval_map_iff Subtype.val Subtype.val_injective (fun _ _ => Iff.rfl)
    (DenseFinite.constants (DenseMatrix.representatives L)) (DenseFinite.real y.2) u.2 v.2
    ((Compact.arithmeticCompile spec A).guard u.1 y.1 v.1))

end RegisterAutomata.CompactWire
