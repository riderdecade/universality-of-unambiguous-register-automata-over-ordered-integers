import RegisterAutomata.PSpace.Lang.Eval
import RegisterAutomata.PSpace.Lang.Runtime.Wrappers

namespace RegisterAutomata.PSpace.Lang

open RegisterAutomata.PSpace

/-- Membership in PSPACE from AL evaluations within polynomial space. -/
theorem inPSPACE_of_al {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (p : Polynomial ℕ) (promise yes : List Bool → Prop)
    (h : ∀ x, promise x → ∃ b t sp,
      (b = true ↔ yes x) ∧
      Eval P [] (.call P.main [.lit (bitsV x)]) (bitsV [b]) t sp ∧
      sp ≤ p.eval x.length) :
    InPSPACE promise yes := by
  by_cases hex : ∃ x, promise x
  · obtain ⟨x0, hx0⟩ := hex
    have hP : Runtime.AllowedProgram P := by
      obtain ⟨_, _, _, _, heval, _⟩ := h x0 hx0
      exact heval.1
    apply Runtime.inPSPACE_of_source P hP p promise yes
    intro x hx
    obtain ⟨b, t, sp, hb, heval, hsp⟩ := h x hx
    exact ⟨b, t, sp, hb, heval.2, hsp⟩
  · apply Machine.inPSPACE_of_prog (Runtime.wholeProg P) (Equiv.refl Bool)
      (Equiv.refl Bool) 0 promise yes
    intro x hx
    exact absurd ⟨x, hx⟩ hex

/-- Polynomial-time computability from AL evaluations within polynomial time
and space. -/
theorem polyTime_of_al {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (q : Polynomial ℕ) (f : List Bool → List Bool)
    (h : ∀ x, ∃ t sp,
      Eval P [] (.call P.main [.lit (bitsV x)]) (bitsV (f x)) t sp ∧
      t ≤ q.eval x.length ∧ sp ≤ q.eval x.length) :
    PolyTimeComputable f := by
  have hP : Runtime.AllowedProgram P := by
    obtain ⟨t, sp, heval, _⟩ := h []
    exact heval.1
  apply Runtime.polyTime_of_source P hP q f
  intro x
  obtain ⟨t, sp, heval, ht, hsp⟩ := h x
  exact ⟨t, sp, heval.2, ht, hsp⟩

end RegisterAutomata.PSpace.Lang
