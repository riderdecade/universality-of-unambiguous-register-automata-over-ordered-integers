import RegisterAutomata.Compact.CompactWireCheckerStep

namespace RegisterAutomata.CompactWire
open WireAutomaton

def sourceConfigs (v : CompileArgs × Nat) : Nat := controlSize v.1*(v.2+1)^registerCount v.1
def pairConfigs (v : CompileArgs × Nat) : Nat := sourceConfigs v+2*(v.2+1)^1

theorem sourceConfigs_primrec : Primrec sourceConfigs :=
  Primrec.nat_mul.comp (controlSize_primrec.comp Primrec.fst)
    (nat_pow_primrec.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))
      (registerCount_primrec.comp Primrec.fst))

theorem pairConfigs_primrec : Primrec pairConfigs :=
  Primrec.nat_add.comp sourceConfigs_primrec
    (Primrec.nat_mul.comp (Primrec.const 2)
      (nat_pow_primrec.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)) (Primrec.const 1)))

def pairTransition (v : EnabledArgs) : Nat :=
  let N := sourceConfigs (v.1,v.2.1)
  if v.2.2.2.1 < N then
    if v.2.2.2.2 < N then (if enabledEntry v then 1 else 0) else 0
  else if v.2.2.2.2 < N then 0
  else if checkerEnabled (v.1.1,v.2.1,v.2.2.1,v.2.2.2.1-N,v.2.2.2.2-N) then 1 else 0

theorem pairTransition_primrec : Primrec pairTransition := by
  have hL : Primrec (fun v : EnabledArgs => v.2.1) := Primrec.fst.comp Primrec.snd
  have hx : Primrec (fun v : EnabledArgs => v.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hp : Primrec (fun v : EnabledArgs => v.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have ht : Primrec (fun v : EnabledArgs => v.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hN : Primrec (fun v : EnabledArgs => sourceConfigs (v.1,v.2.1)) :=
    sourceConfigs_primrec.comp (Primrec.fst.pair hL)
  have hcheck : Primrec (fun v : EnabledArgs => checkerEnabled
      (v.1.1,v.2.1,v.2.2.1,v.2.2.2.1-sourceConfigs (v.1,v.2.1),
        v.2.2.2.2-sourceConfigs (v.1,v.2.1))) :=
    checkerEnabled_primrec.comp ((Primrec.fst.comp Primrec.fst).pair
    (hL.pair (hx.pair ((Primrec.nat_sub.comp hp hN).pair (Primrec.nat_sub.comp ht hN)))))
  have hsrc : Primrec (fun v : EnabledArgs => if enabledEntry v then (1 : Nat) else 0) :=
    Primrec.ite (Primrec.eq.comp enabledEntry_primrec (Primrec.const true)) (Primrec.const 1) (Primrec.const 0)
  have hchk : Primrec (fun v : EnabledArgs => if checkerEnabled
      (v.1.1,v.2.1,v.2.2.1,v.2.2.2.1-sourceConfigs (v.1,v.2.1),
        v.2.2.2.2-sourceConfigs (v.1,v.2.1)) then (1 : Nat) else 0) :=
    Primrec.ite (Primrec.eq.comp hcheck (Primrec.const true)) (Primrec.const 1) (Primrec.const 0)
  exact Primrec.ite (Primrec.nat_lt.comp hp hN)
    (Primrec.ite (Primrec.nat_lt.comp ht hN) hsrc (Primrec.const 0))
    (Primrec.ite (Primrec.nat_lt.comp ht hN) (Primrec.const 0) hchk)

theorem pairEquiv_left {q k r j L : Nat} (p : Fin (q*(L+1)^k)) :
    DenseIndex.pairEquiv q k r j L (Fin.castAdd (r*(L+1)^j) p) =
      Sum.inl (DenseIndex.configurationEquiv q k L p) := by
  simp [DenseIndex.pairEquiv]

theorem pairEquiv_right {q k r j L : Nat} (p : Fin (r*(L+1)^j)) :
    DenseIndex.pairEquiv q k r j L (Fin.natAdd (q*(L+1)^k) p) =
      Sum.inr (DenseIndex.configurationEquiv r j L p) := by
  simp [DenseIndex.pairEquiv]

theorem pairTransition_spec {a q k c s L : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c)
    (p t : Fin ((q*(s+2)^k+1)*(L+1)^(k+1)+2*(L+1)^1))
    (x : Fin ((a*(s+2)+1)*L)) :
    (pairTransition (compileInput spec A,L,x.val,p.val,t.val) : Int) =
      DenseMatrix.transition (DenseMatrix.representatives L)
        (Compact.arithmeticCompile spec A) (Compact.arithmeticCompile spec (Compact.trivialAutomaton a c))
        (DenseStream.letterEquiv (a*(s+2)+1) L x)
        (DenseIndex.pairEquiv (q*(s+2)^k+1) (k+1) 2 1 L p)
        (DenseIndex.pairEquiv (q*(s+2)^k+1) (k+1) 2 1 L t) := by
  let N := (q*(s+2)^k+1)*(L+1)^(k+1)
  have hN : sourceConfigs (compileInput spec A,L) = N := rfl
  refine Fin.addCases (fun p => ?_) (fun p => ?_) p
  all_goals refine Fin.addCases (fun t => ?_) (fun t => ?_) t
  all_goals have hpN : ¬ N+p.val < N := by omega
  all_goals have htN : ¬ N+t.val < N := by omega
  all_goals simp only [N] at hN hpN htN
  all_goals simp only [pairTransition,hN,Fin.val_castAdd,Fin.val_natAdd,p.isLt,t.isLt,
    hpN,htN,ite_true,ite_false,Nat.add_sub_cancel_left,pairEquiv_left,pairEquiv_right]
  · change ((if enabledEntry (compileInput spec A,L,x.val,p.val,t.val) then 1 else 0 : Nat) : Int) =
      if FiniteMatrixRuns.checkedStep (D := DenseIndex.Value L) (Compact.arithmeticCompile spec A) _ _ _ _ then 1 else 0
    rw [enabledEntry_spec]
    split_ifs <;> rfl
  · rfl
  · rfl
  · change ((if checkerEnabled (specWire spec,L,x.val,p.val,t.val) then 1 else 0 : Nat) : Int) =
      if FiniteMatrixRuns.checkedStep (D := DenseIndex.Value L) (Compact.arithmeticCompile spec (Compact.trivialAutomaton a c)) _ _ _ _ then 1 else 0
    rw [checkerEnabled_spec]
    split_ifs <;> rfl

end RegisterAutomata.CompactWire
