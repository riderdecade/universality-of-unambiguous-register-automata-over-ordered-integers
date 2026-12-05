import RegisterAutomata.PSpace.Machine.Prog

namespace RegisterAutomata.PSpace.Machine

open Turing

/-- Compile a finite-control stack program to Mathlib's bundled machine. -/
def compile {L : Layout} (P : Prog L) : FinTM2 where
  K := L.K
  k₀ := L.k₀
  k₁ := L.k₁
  Γ := L.Γ
  Λ := P.Label
  main := P.main
  σ := P.Var
  initialState := P.initial
  m := P.code

@[simp] theorem compile_step {L : Layout} (P : Prog L) :
    (compile P).step = Turing.TM2.step P.code := rfl

end RegisterAutomata.PSpace.Machine
