import RegisterAutomata.Compact.CompactWirePairBoundary

/-! Scalar signed square-boundary queries. The finite sign multiplication
is executable on all inputs, and is used only with the proved sign ranges. -/
namespace RegisterAutomata.CompactWire
open WireAutomaton

def signedProduct (x y : Int) : Int :=
  if x=0 then 0 else if y=0 then 0 else if x=y then 1 else -1

theorem signedProduct_primrec : Primrec₂ signedProduct :=
  Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 0)
      (Primrec.ite (Primrec.eq.comp Primrec.fst Primrec.snd) (Primrec.const 1) (Primrec.const (-1))))

theorem signedProduct_eq (x y : Int) (hx : x=-1 ∨ x=0 ∨ x=1) (hy : y=-1 ∨ y=0 ∨ y=1) :
    signedProduct x y = x*y := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide

def squareInitial (v : BoundaryArgs) : Int :=
  let M := pairConfigs (v.1,v.2.1)
  signedProduct (pairInitial (v.1,v.2.1,v.2.2/M)) (pairInitial (v.1,v.2.1,v.2.2%M))

def squareFinal (v : BoundaryArgs) : Int :=
  let M := pairConfigs (v.1,v.2.1)
  signedProduct (pairFinal (v.1,v.2.1,v.2.2/M)) (pairFinal (v.1,v.2.1,v.2.2%M))

theorem squareInitial_primrec : Primrec squareInitial := by
  have hL : Primrec (fun v : BoundaryArgs => v.2.1) := Primrec.fst.comp Primrec.snd
  have hp : Primrec (fun v : BoundaryArgs => v.2.2) := Primrec.snd.comp Primrec.snd
  have hM : Primrec (fun v : BoundaryArgs => pairConfigs (v.1,v.2.1)) := pairConfigs_primrec.comp (Primrec.fst.pair hL)
  exact signedProduct_primrec.comp
    (pairInitial_primrec.comp (Primrec.fst.pair (hL.pair (Primrec.nat_div.comp hp hM))))
    (pairInitial_primrec.comp (Primrec.fst.pair (hL.pair (Primrec.nat_mod.comp hp hM))))

theorem squareFinal_primrec : Primrec squareFinal := by
  have hL : Primrec (fun v : BoundaryArgs => v.2.1) := Primrec.fst.comp Primrec.snd
  have hp : Primrec (fun v : BoundaryArgs => v.2.2) := Primrec.snd.comp Primrec.snd
  have hM : Primrec (fun v : BoundaryArgs => pairConfigs (v.1,v.2.1)) := pairConfigs_primrec.comp (Primrec.fst.pair hL)
  exact signedProduct_primrec.comp
    (pairFinal_primrec.comp (Primrec.fst.pair (hL.pair (Primrec.nat_div.comp hp hM))))
    (pairFinal_primrec.comp (Primrec.fst.pair (hL.pair (Primrec.nat_mod.comp hp hM))))

theorem squareInitial_computable : Computable squareInitial := squareInitial_primrec.to_comp
theorem squareFinal_computable : Computable squareFinal := squareFinal_primrec.to_comp

theorem squareInitial_spec {a q k c s L : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c)
    (p : Fin (DenseProgram.size (q*(s+2)^k+1) (k+1) 2 1 L)) :
    squareInitial (compileInput spec A,L,p.val) =
      DenseProgram.initial (Compact.arithmeticCompile spec A)
        (Compact.arithmeticCompile spec (Compact.trivialAutomaton a c)) L () p := by
  let u := finProdFinEquiv.symm p
  change signedProduct
    (pairInitial (compileInput spec A,L,u.1.val)) (pairInitial (compileInput spec A,L,u.2.val)) = _
  rw [signedProduct_eq _ _ (Or.inr (pairInitial_range _)) (Or.inr (pairInitial_range _))]
  rw [pairInitial_spec,pairInitial_spec]
  rfl

theorem squareFinal_spec {a q k c s L : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c)
    (p : Fin (DenseProgram.size (q*(s+2)^k+1) (k+1) 2 1 L)) :
    squareFinal (compileInput spec A,L,p.val) =
      DenseProgram.final (Compact.arithmeticCompile spec A)
        (Compact.arithmeticCompile spec (Compact.trivialAutomaton a c)) L p () := by
  let u := finProdFinEquiv.symm p
  change signedProduct
    (pairFinal (compileInput spec A,L,u.1.val)) (pairFinal (compileInput spec A,L,u.2.val)) = _
  rw [signedProduct_eq _ _ (pairFinal_range _) (pairFinal_range _)]
  rw [pairFinal_spec,pairFinal_spec]
  rfl

end RegisterAutomata.CompactWire
