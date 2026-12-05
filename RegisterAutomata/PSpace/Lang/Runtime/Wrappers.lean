import RegisterAutomata.PSpace.Lang.Runtime.Whole

namespace RegisterAutomata.PSpace.Lang.Runtime

open RegisterAutomata.PSpace
open RegisterAutomata.PSpace.Machine

/-- **PSPACE membership from a source evaluation.**  If, on every promised input,
the AL program evaluates its main call to the one-bit answer within space
`p (|x|)` (in the source ledger), then the promise problem is in PSPACE.  The
program may use only the instructions that have finite microcode. -/
theorem inPSPACE_of_source {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (hP : AllowedProgram P) (p : Polynomial ℕ)
    (promise yes : List Bool → Prop)
    (h : ∀ x, promise x → ∃ b t sp,
      (b = true ↔ yes x) ∧
      SourceEval P [] (mainCall P x) (bitsV [b]) t sp ∧
      sp ≤ p.eval x.length) :
    InPSPACE promise yes := by
  set K := 6 + 2000 * (coreSubsetDispatcher P).pushBound with hK
  apply Machine.inPSPACE_of_prog (wholeProg P) (Equiv.refl Bool) (Equiv.refl Bool)
    (Polynomial.C 5 * Polynomial.X + Polynomial.C 2 +
      Polynomial.C (4 * K) * (p + Polynomial.C 1)) promise yes
  intro x hx
  obtain ⟨b, t, sp, hb, hsrc, hsp⟩ := h x hx
  obtain ⟨T, S, hexec, hS, _⟩ := whole_exec hP hsrc
  refine ⟨b, T, S, hb, hexec, ?_⟩
  have hev : (Polynomial.C 5 * Polynomial.X + Polynomial.C 2 +
      Polynomial.C (4 * K) * (p + Polynomial.C 1)).eval x.length =
      5 * x.length + 2 + 4 * K * (p.eval x.length + 1) := by
    simp [Polynomial.eval_add, Polynomial.eval_mul]
  rw [hev]
  have h1 : K * (4 * (sp + 1)) ≤ 4 * K * (p.eval x.length + 1) := by
    have : 4 * (sp + 1) ≤ 4 * (p.eval x.length + 1) := by omega
    calc K * (4 * (sp + 1)) ≤ K * (4 * (p.eval x.length + 1)) :=
          Nat.mul_le_mul_left _ this
      _ = 4 * K * (p.eval x.length + 1) := by ring
  have hS' : S ≤ 5 * x.length + 2 + K * (4 * (sp + 1)) := hS
  omega

/-- **Polynomial-time computability from a source evaluation.**  If the AL
program evaluates its main call to `bitsV (f x)` within polynomial time and
space in the source ledger, then `f` is polynomial-time computable. -/
theorem polyTime_of_source {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (hP : AllowedProgram P) (q : Polynomial ℕ)
    (f : List Bool → List Bool)
    (h : ∀ x, ∃ t sp,
      SourceEval P [] (mainCall P x) (bitsV (f x)) t sp ∧
      t ≤ q.eval x.length ∧ sp ≤ q.eval x.length) :
    PolyTimeComputable f := by
  apply Machine.polyTime_of_prog (wholeProg P) (Equiv.refl Bool) (Equiv.refl Bool)
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 6 +
      Polynomial.C 8000 * ((q + Polynomial.C 1) * (Polynomial.C 2 * q + Polynomial.C 1)) +
      Polynomial.C 28 * (q + Polynomial.C 1))
    f
  intro x
  obtain ⟨t, sp, hsrc, ht, hsp⟩ := h x
  obtain ⟨T, S, hexec, _, hT⟩ := whole_exec hP hsrc
  refine ⟨T, S, hexec, ?_⟩
  have hev : (Polynomial.C 2 * Polynomial.X + Polynomial.C 6 +
      Polynomial.C 8000 * ((q + Polynomial.C 1) * (Polynomial.C 2 * q + Polynomial.C 1)) +
      Polynomial.C 28 * (q + Polynomial.C 1)).eval x.length =
      2 * x.length + 6 +
        8000 * ((q.eval x.length + 1) * (2 * q.eval x.length + 1)) +
        28 * (q.eval x.length + 1) := by
    simp [Polynomial.eval_add, Polynomial.eval_mul]
  rw [hev]
  have h2 : (sp + 1) * (2 * t + 1) ≤
      (q.eval x.length + 1) * (2 * q.eval x.length + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h1 : 2000 * (4 * (sp + 1)) * (2 * t + 1) ≤
      8000 * ((q.eval x.length + 1) * (2 * q.eval x.length + 1)) := by
    calc 2000 * (4 * (sp + 1)) * (2 * t + 1) = 8000 * ((sp + 1) * (2 * t + 1)) := by
          ring
      _ ≤ 8000 * ((q.eval x.length + 1) * (2 * q.eval x.length + 1)) :=
          Nat.mul_le_mul_left _ h2
  have h3 : 7 * (4 * (sp + 1)) ≤ 28 * (q.eval x.length + 1) := by omega
  exact (hT.trans (by
    apply Nat.le_of_lt_succ
    have := Nat.add_le_add (Nat.add_le_add (Nat.le_refl (2 * x.length + 2)) h1)
      (Nat.add_le_add h3 (Nat.le_refl 4))
    omega))

end RegisterAutomata.PSpace.Lang.Runtime
