import RegisterAutomata.Compact.CompactWirePair

namespace RegisterAutomata.CompactWire
open WireAutomaton
open scoped BigOperators

abbrev SquareArgs := CompileArgs × Nat × Nat × Nat

def squareTerm (v : SquareArgs × Nat) : Nat :=
  let M := pairConfigs (v.1.1,v.1.2.1)
  pairTransition (v.1.1,v.1.2.1,v.2,v.1.2.2.1/M,v.1.2.2.2/M) *
    pairTransition (v.1.1,v.1.2.1,v.2,v.1.2.2.1%M,v.1.2.2.2%M)

theorem squareTerm_primrec : Primrec squareTerm := by
  have ha : Primrec (fun v : SquareArgs × Nat => v.1.1) := Primrec.fst.comp Primrec.fst
  have hL : Primrec (fun v : SquareArgs × Nat => v.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hi : Primrec (fun v : SquareArgs × Nat => v.1.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hj : Primrec (fun v : SquareArgs × Nat => v.1.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hM := pairConfigs_primrec.comp (ha.pair hL)
  exact Primrec.nat_mul.comp
    (pairTransition_primrec.comp (ha.pair (hL.pair (Primrec.snd.pair
      ((Primrec.nat_div.comp hi hM).pair (Primrec.nat_div.comp hj hM))))))
    (pairTransition_primrec.comp (ha.pair (hL.pair (Primrec.snd.pair
      ((Primrec.nat_mod.comp hi hM).pair (Primrec.nat_mod.comp hj hM))))))

theorem foldSum_primrec {α : Type} [Primcodable α] (f : α → Nat → Nat)
    (hf : Primrec₂ f) : Primrec (fun v : α × Nat × Nat => MatrixEntry.foldSum (f v.1) v.2.1 v.2.2) := by
  have hg : Primrec₂ (fun a (p : Nat × Nat) => p.2+f a p.1) :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
  have hp : Primrec₂ (fun a (n : Nat) => Nat.rec (motive := fun _ => Nat) 0 (fun i acc => acc+f a i) n) :=
    Primrec.nat_rec (Primrec.const 0) hg
  have he (a : α) (n : Nat) : Nat.rec (motive := fun _ => Nat) 0 (fun i acc => acc+f a i) n = ∑ i ∈ Finset.range n, f a i := by
    induction n with
    | zero => simp
    | succ n ih => simpa only [Nat.rec_add_one,Finset.sum_range_succ] using congrArg (fun x => x+f a n) ih
  exact (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
    (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).of_eq (fun v => by
      rw [MatrixEntry.foldSum_eq,he])

def squareEntry (v : SquareArgs) : Nat :=
  MatrixEntry.foldSum (fun x => squareTerm (v,x)) (alphabetSize v.1*v.2.1) 0

attribute [local irreducible] squareTerm in
theorem squareEntry_primrec : Primrec squareEntry := by
  have hf : Primrec (fun v : SquareArgs × Nat × Nat =>
      MatrixEntry.foldSum (fun x => squareTerm (v.1,x)) v.2.1 v.2.2) :=
    foldSum_primrec (fun v x => squareTerm (v,x)) squareTerm_primrec
  have hn : Primrec (fun v : SquareArgs => alphabetSize v.1*v.2.1) :=
    Primrec.nat_mul.comp (alphabetSize_primrec.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  exact hf.comp (Primrec.id.pair (hn.pair (Primrec.const 0)))

theorem squareEntry_spec {a q k c s L : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c)
    (i j : Fin (DenseProgram.size (q*(s+2)^k+1) (k+1) 2 1 L)) :
    (squareEntry (compileInput spec A,L,i.val,j.val) : Int) =
      DenseStream.matrix (Compact.arithmeticCompile spec A)
        (Compact.arithmeticCompile spec (Compact.trivialAutomaton a c)) L i j := by
  rw [squareEntry,MatrixEntry.foldSum_eq,zero_add,Nat.cast_sum]
  change (∑ x ∈ Finset.range ((a*(s+2)+1)*L), (squareTerm ((compileInput spec A,L,i.val,j.val),x) : Int)) = _
  rw [← Fin.sum_univ_eq_sum_range]
  rw [DenseStream.matrix,MatrixEntry.sumFin_eq]
  apply Finset.sum_congr rfl
  intro x hx
  let p := finProdFinEquiv.symm i
  let t := finProdFinEquiv.symm j
  change (squareTerm ((compileInput spec A,L,i.val,j.val),x.val) : Int) = _
  simp only [squareTerm,Nat.cast_mul]
  change (pairTransition (compileInput spec A,L,x.val,p.1.val,t.1.val) : Int) *
    (pairTransition (compileInput spec A,L,x.val,p.2.val,t.2.val) : Int) = _
  rw [pairTransition_spec,pairTransition_spec]
  rfl

end RegisterAutomata.CompactWire
