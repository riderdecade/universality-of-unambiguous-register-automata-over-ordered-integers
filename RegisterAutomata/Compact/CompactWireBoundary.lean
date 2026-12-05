import RegisterAutomata.Compact.CompactWireEnabled

namespace RegisterAutomata.CompactWire
open WireAutomaton

def initialEntry (p : Nat) : Bool := decide (p = 0)
def configurationFinal (v : CompileArgs × Nat × Nat) : Bool :=
  finalEntry (v.1,denseControl (registerCount v.1,v.2.1,v.2.2))

theorem initialEntry_primrec : Primrec initialEntry :=
  (Primrec.eq.comp Primrec.id (Primrec.const 0)).decide

theorem configurationFinal_primrec : Primrec configurationFinal :=
  finalEntry_primrec.comp (Primrec.fst.pair
    (denseControl_primrec.comp ((registerCount_primrec.comp Primrec.fst).pair Primrec.snd)))

theorem configuration_zero (q k L : Nat) (hq : 0 < q) :
    DenseIndex.configurationEquiv q k L ⟨0,by positivity⟩ =
      (⟨0,hq⟩,fun _ => DenseFinite.bottom (DenseMatrix.representatives L)) := by
  apply Prod.ext
  · apply Fin.ext
    rw [← denseControl_spec]
    simp [denseControl]
  · funext i
    apply Subtype.ext
    rw [← denseDigit_spec]
    simp [denseDigit,PostfixGuard.rankValue,DenseFinite.bottom]

theorem initialEntry_spec {a q k c s L : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (p : Fin ((q*(s+2)^k+1)*(L+1)^(k+1))) :
    initialEntry p.val = decide
      (DenseIndex.configurationEquiv (q*(s+2)^k+1) (k+1) L p =
        ((Compact.arithmeticCompile spec A).initial,
          fun _ => DenseFinite.bottom (DenseMatrix.representatives L))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [initialEntry,decide_eq_true_eq]
  have hz : DenseIndex.configurationEquiv (q*(s+2)^k+1) (k+1) L ⟨0,by positivity⟩ =
      ((Compact.arithmeticCompile spec A).initial,
        fun _ => DenseFinite.bottom (DenseMatrix.representatives L)) := by
    simpa only [Compact.arithmeticCompile,Fin.mk_zero] using
      configuration_zero (q*(s+2)^k+1) (k+1) L (by omega)
  rw [← hz]
  rw [Equiv.apply_eq_iff_eq]
  exact ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩

theorem configurationFinal_spec {a q k c s L : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (p : Fin ((q*(s+2)^k+1)*(L+1)^(k+1))) :
    configurationFinal (compileInput spec A,L,p.val) =
      (Compact.arithmeticCompile spec A).final
        (DenseIndex.configurationEquiv (q*(s+2)^k+1) (k+1) L p).1 := by
  change finalEntry (compileInput spec A,denseControl (k+1,L,p.val)) = _
  rw [denseControl_spec p,finalEntry_spec]

end RegisterAutomata.CompactWire
