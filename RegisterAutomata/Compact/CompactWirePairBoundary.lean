import RegisterAutomata.Compact.CompactWirePair

/-! Signed boundary queries on the two separately numbered configuration
blocks. Only original final flags are queried; no transition table is expanded. -/
namespace RegisterAutomata.CompactWire
open WireAutomaton

abbrev BoundaryArgs := CompileArgs × Nat × Nat

def pairInitial (v : BoundaryArgs) : Int :=
  let N := sourceConfigs (v.1,v.2.1)
  if v.2.2 < N then (if initialEntry v.2.2 then 1 else 0)
  else if initialEntry (v.2.2-N) then 1 else 0

def pairFinal (v : BoundaryArgs) : Int :=
  let N := sourceConfigs (v.1,v.2.1)
  if v.2.2 < N then (if configurationFinal v then 1 else 0)
  else if denseControl (1,v.2.1,v.2.2-N) = 1 then -1 else 0

theorem pairInitial_primrec : Primrec pairInitial := by
  have hp : Primrec (fun v : BoundaryArgs => v.2.2) := Primrec.snd.comp Primrec.snd
  have hN : Primrec (fun v : BoundaryArgs => sourceConfigs (v.1,v.2.1)) :=
    sourceConfigs_primrec.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))
  exact Primrec.ite (Primrec.nat_lt.comp hp hN)
    (Primrec.ite (Primrec.eq.comp (initialEntry_primrec.comp hp) (Primrec.const true))
      (Primrec.const (1 : Int)) (Primrec.const 0))
    (Primrec.ite (Primrec.eq.comp (initialEntry_primrec.comp (Primrec.nat_sub.comp hp hN))
      (Primrec.const true)) (Primrec.const (1 : Int)) (Primrec.const 0))

theorem pairFinal_primrec : Primrec pairFinal := by
  have hp : Primrec (fun v : BoundaryArgs => v.2.2) := Primrec.snd.comp Primrec.snd
  have hL : Primrec (fun v : BoundaryArgs => v.2.1) := Primrec.fst.comp Primrec.snd
  have hN : Primrec (fun v : BoundaryArgs => sourceConfigs (v.1,v.2.1)) :=
    sourceConfigs_primrec.comp (Primrec.fst.pair hL)
  have hc : Primrec (fun v : BoundaryArgs => denseControl (1,v.2.1,v.2.2-sourceConfigs (v.1,v.2.1))) :=
    denseControl_primrec.comp ((Primrec.const 1).pair (hL.pair (Primrec.nat_sub.comp hp hN)))
  exact Primrec.ite (Primrec.nat_lt.comp hp hN)
    (Primrec.ite (Primrec.eq.comp configurationFinal_primrec (Primrec.const true))
      (Primrec.const (1 : Int)) (Primrec.const 0))
    (Primrec.ite (Primrec.eq.comp hc (Primrec.const 1))
      (Primrec.const (-1 : Int)) (Primrec.const 0))

theorem pairInitial_computable : Computable pairInitial := pairInitial_primrec.to_comp
theorem pairFinal_computable : Computable pairFinal := pairFinal_primrec.to_comp

theorem pairInitial_range (v : BoundaryArgs) : pairInitial v = 0 ∨ pairInitial v = 1 := by
  by_cases h : v.2.2 < sourceConfigs (v.1,v.2.1)
  all_goals by_cases h₁ : initialEntry v.2.2 = true
  all_goals by_cases h₂ : initialEntry (v.2.2-sourceConfigs (v.1,v.2.1)) = true
  all_goals simp [pairInitial,h,h₁,h₂]

theorem pairFinal_range (v : BoundaryArgs) : pairFinal v = -1 ∨ pairFinal v = 0 ∨ pairFinal v = 1 := by
  by_cases h : v.2.2 < sourceConfigs (v.1,v.2.1)
  all_goals by_cases h₁ : configurationFinal v = true
  all_goals by_cases h₂ : denseControl (1,v.2.1,v.2.2-sourceConfigs (v.1,v.2.1)) = 1
  all_goals simp [pairFinal,h,h₁,h₂]

theorem checker_final {a c s : Nat} (spec : Prefix.CoreSpec s c) (p : Fin 2) :
    (Compact.arithmeticCompile spec (Compact.trivialAutomaton a c)).final p = decide (p.val = 1) := by
  fin_cases p <;> rfl

theorem pairInitial_spec {a q k c s L : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c)
    (p : Fin ((q*(s+2)^k+1)*(L+1)^(k+1)+2*(L+1)^1)) :
    pairInitial (compileInput spec A,L,p.val) =
      DenseMatrix.initial (DenseMatrix.representatives L)
        (Compact.arithmeticCompile spec A) (Compact.arithmeticCompile spec (Compact.trivialAutomaton a c))
        () (DenseIndex.pairEquiv (q*(s+2)^k+1) (k+1) 2 1 L p) := by
  let N := (q*(s+2)^k+1)*(L+1)^(k+1)
  have hN : sourceConfigs (compileInput spec A,L) = N := rfl
  simp only [N] at hN
  refine Fin.addCases (fun p => ?_) (fun p => ?_) p
  · simp only [pairInitial,hN,Fin.val_castAdd,p.isLt,ite_true,pairEquiv_left]
    change (if initialEntry p.val then (1 : Int) else 0) =
      if DenseIndex.configurationEquiv (q*(s+2)^k+1) (k+1) L p =
        ((Compact.arithmeticCompile spec A).initial,fun _ => DenseFinite.bottom (DenseMatrix.representatives L)) then 1 else 0
    simpa only [decide_eq_true_eq] using congrArg (fun b : Bool => if b then (1 : Int) else 0) (initialEntry_spec spec A p)
  · have hpN : ¬ N+p.val < N := by omega
    simp only [N] at hN hpN
    simp only [pairInitial,hN,Fin.val_natAdd,hpN,ite_false,Nat.add_sub_cancel_left,pairEquiv_right]
    change (if initialEntry p.val then (1 : Int) else 0) =
      if DenseIndex.configurationEquiv 2 1 L p =
        ((Compact.arithmeticCompile spec (Compact.trivialAutomaton a c)).initial,
          fun _ => DenseFinite.bottom (DenseMatrix.representatives L)) then 1 else 0
    have hi := initialEntry_spec spec (Compact.trivialAutomaton a c) p
    change initialEntry p.val = decide (DenseIndex.configurationEquiv 2 1 L p =
        ((Compact.arithmeticCompile spec (Compact.trivialAutomaton a c)).initial,
          fun _ => DenseFinite.bottom (DenseMatrix.representatives L))) at hi
    simpa only [decide_eq_true_eq] using congrArg (fun b : Bool => if b then (1 : Int) else 0) hi

theorem pairFinal_spec {a q k c s L : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c)
    (p : Fin ((q*(s+2)^k+1)*(L+1)^(k+1)+2*(L+1)^1)) :
    pairFinal (compileInput spec A,L,p.val) =
      DenseMatrix.final (DenseMatrix.representatives L)
        (Compact.arithmeticCompile spec A) (Compact.arithmeticCompile spec (Compact.trivialAutomaton a c))
        (DenseIndex.pairEquiv (q*(s+2)^k+1) (k+1) 2 1 L p) () := by
  let N := (q*(s+2)^k+1)*(L+1)^(k+1)
  have hN : sourceConfigs (compileInput spec A,L) = N := rfl
  simp only [N] at hN
  refine Fin.addCases (fun p => ?_) (fun p => ?_) p
  · simp only [pairFinal,hN,Fin.val_castAdd,p.isLt,ite_true,pairEquiv_left]
    change (if configurationFinal (compileInput spec A,L,p.val) then (1 : Int) else 0) = _
    exact congrArg (fun b : Bool => if b then (1 : Int) else 0) (configurationFinal_spec spec A p)
  · have hpN : ¬ N+p.val < N := by omega
    simp only [N] at hN hpN
    simp only [pairFinal,hN,Fin.val_natAdd,hpN,ite_false,Nat.add_sub_cancel_left,pairEquiv_right]
    change (if denseControl (1,L,p.val) = 1 then (-1 : Int) else 0) =
      -(if (Compact.arithmeticCompile spec (Compact.trivialAutomaton a c)).final
        (DenseIndex.configurationEquiv 2 1 L p).1 then 1 else 0)
    rw [denseControl_spec p,checker_final]
    simp only [decide_eq_true_eq]
    split_ifs <;> rfl

end RegisterAutomata.CompactWire
