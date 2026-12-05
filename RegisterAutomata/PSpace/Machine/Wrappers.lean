import RegisterAutomata.PSpace.Machine.CompileCorrect

namespace RegisterAutomata.PSpace.Machine

open Turing

/-- Put a binary input on the designated input stack and leave all others empty. -/
def initStacks (L : Layout) (eIn : L.Γ L.k₀ ≃ Bool) (x : List Bool) : Stacks L :=
  fun k =>
    @dite (List (L.Γ k)) (k = L.k₀) (L.decidableEqK k L.k₀)
      (fun h => by rw [h]; exact x.map eIn.symm)
      (fun _ => [])

/-- Put a binary output on the designated output stack and leave all others empty. -/
def finalStacks (L : Layout) (eOut : L.Γ L.k₁ ≃ Bool) (y : List Bool) : Stacks L :=
  fun k =>
    @dite (List (L.Γ k)) (k = L.k₁) (L.decidableEqK k L.k₁)
      (fun h => by rw [h]; exact y.map eOut.symm)
      (fun _ => [])

theorem compile_finiteAlphabets {L : Layout} (P : Prog L) :
    FiniteAlphabets (compile P) := by
  intro k
  change Finite (L.Γ k)
  exact @Finite.of_fintype (L.Γ k) (L.fintypeΓ k)

@[simp]
theorem startCfg_initStacks {L : Layout} (P : Prog L)
    (eIn : L.Γ L.k₀ ≃ Bool) (x : List Bool) :
    startCfg P (initStacks L eIn x) =
      initList (compile P) (x.map eIn.symm) := by
  rfl

@[simp]
theorem haltCfg_finalStacks {L : Layout} (P : Prog L)
    (eOut : L.Γ L.k₁ ≃ Bool) (y : List Bool) :
    haltCfg P (finalStacks L eOut y) =
      haltList (compile P) (y.map eOut.symm) := by
  rfl

theorem machineRun_initStacks {L : Layout} (P : Prog L)
    (eIn : L.Γ L.k₀ ≃ Bool) (x : List Bool) (t : ℕ) :
    machineRun P (initStacks L eIn x) t =
      run (compile P) (x.map eIn.symm) t := by
  unfold machineRun run
  rw [startCfg_initStacks]

def Exec.toOutputs {L : Layout} {P : Prog L} {eIn : L.Γ L.k₀ ≃ Bool}
    {eOut : L.Γ L.k₁ ≃ Bool} {x y : List Bool} {t sp : ℕ}
    (h : Exec P (initStacks L eIn x) (finalStacks L eOut y) t sp) :
    TM2Outputs (compile P) (x.map eIn.symm) (some (y.map eOut.symm)) := by
  refine { steps := t, evals_in_steps := ?_ }
  have hrun := h.1
  rw [machineRun_initStacks, haltCfg_finalStacks] at hrun
  exact hrun

def Exec.toOutputsInTime {L : Layout} {P : Prog L} {eIn : L.Γ L.k₀ ≃ Bool}
    {eOut : L.Γ L.k₁ ≃ Bool} {x y : List Bool} {t sp bound : ℕ}
    (h : Exec P (initStacks L eIn x) (finalStacks L eOut y) t sp)
    (ht : t ≤ bound) :
    TM2OutputsInTime (compile P) (x.map eIn.symm) (some (y.map eOut.symm)) bound := by
  exact { toEvalsTo := h.toOutputs, steps_le_m := by simpa [Exec.toOutputs] using ht }

theorem inPSPACE_of_prog {L : Layout} (P : Prog L)
    (eIn : L.Γ L.k₀ ≃ Bool) (eOut : L.Γ L.k₁ ≃ Bool) (p : Polynomial ℕ)
    (promise yes : List Bool → Prop)
    (h : ∀ x, promise x →
      ∃ b t sp,
        (b = true ↔ yes x) ∧
          Exec P (initStacks L eIn x) (finalStacks L eOut [b]) t sp ∧
          sp ≤ p.eval x.length) :
    InPSPACE promise yes := by
  refine ⟨compile P, eIn, eOut, p, compile_finiteAlphabets P, ?_⟩
  intro x hx
  rcases h x hx with ⟨b, t, sp, hb, hexec, hsp⟩
  constructor
  · exact ⟨b, hb, ⟨hexec.toOutputs⟩⟩
  · intro u c hrun
    apply (hexec.2 u c ?_).trans hsp
    rw [machineRun_initStacks]
    exact hrun

theorem polyTime_of_prog {L : Layout} (P : Prog L)
    (eIn : L.Γ L.k₀ ≃ Bool) (eOut : L.Γ L.k₁ ≃ Bool) (q : Polynomial ℕ)
    (f : List Bool → List Bool)
    (h : ∀ x, ∃ t sp,
      Exec P (initStacks L eIn x) (finalStacks L eOut (f x)) t sp ∧
        t ≤ q.eval x.length) :
    PolyTimeComputable f := by
  classical
  refine ⟨{
    tm := compile P
    inputAlphabet := eIn
    outputAlphabet := eOut
    time := q
    outputsFun := ?_
  }, compile_finiteAlphabets P⟩
  intro x
  let t := Classical.choose (h x)
  have htWitness : ∃ sp,
      Exec P (initStacks L eIn x) (finalStacks L eOut (f x)) t sp ∧
        t ≤ q.eval x.length := Classical.choose_spec (h x)
  let sp := Classical.choose htWitness
  have hexecAndTime := Classical.choose_spec htWitness
  have hexec := hexecAndTime.1
  have ht := hexecAndTime.2
  exact hexec.toOutputsInTime ht

end RegisterAutomata.PSpace.Machine
