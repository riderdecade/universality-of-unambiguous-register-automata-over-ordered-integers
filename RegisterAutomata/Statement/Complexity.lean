import Mathlib.Computability.TuringMachine.Computable
import RegisterAutomata.Statement.Encoding

/-!
# The theorem statements

Is universality of unambiguous register automata over the ordered integers with
constants decidable, and what is its complexity? The last two propositions of
this file are the answers, proved in `RegisterAutomata.Results`.

Machine model: Mathlib's `Turing.FinTM2` (finitely many stacks, finite control,
input on stack `k₀`, output on stack `k₁`), with the extra requirement that
every stack alphabet is finite. Mathlib's `FinTM2` only requires finiteness of
the input alphabet, which would allow one stack cell to hold an unbounded
natural number. Space is the total length of all stacks, input included.
Polynomial-time reductions use Mathlib's `Turing.TM2ComputableInPolyTime`.

Problem: binary strings `IntegerBinary.encode (integerWire I)` for an input `I`.
The promise is unambiguity; yes-instances are the universal automata.
-/

namespace RegisterAutomata.PSpace

open Turing

/-- Every stack alphabet of `tm` is finite. -/
def FiniteAlphabets (tm : FinTM2) : Prop :=
  ∀ k, Finite (tm.Γ k)

/-- Total number of symbols on all stacks of a configuration. -/
noncomputable def cfgSpace (tm : FinTM2) (c : tm.Cfg) : ℕ :=
  @Finset.sum tm.K ℕ _ (@Finset.univ tm.K tm.kFin)
    (fun k => ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length)

/-- The configuration after `t` steps, or `none` once the machine has halted. -/
def run (tm : FinTM2) (x : List (tm.Γ tm.k₀)) (t : ℕ) : Option tm.Cfg :=
  (fun o => o.bind tm.step)^[t] (some (initList tm x))

/-- `tm` decides the promise problem `(promise, yes)` on binary strings: on every
promised input it halts with the single output symbol `b`, where `b = true`
exactly for yes-instances, and every configuration of the run uses at most
`p (|x|)` stack cells. -/
def DecidesInSpace (tm : FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)
    (p : Polynomial ℕ) (promise yes : List Bool → Prop) : Prop :=
  ∀ x, promise x →
    (∃ b : Bool, (b = true ↔ yes x) ∧
      Nonempty (TM2Outputs tm (x.map eIn.symm) (some [eOut.symm b]))) ∧
    ∀ t c, run tm (x.map eIn.symm) t = some c → cfgSpace tm c ≤ p.eval x.length

/-- Membership of a promise problem in PSPACE. -/
def InPSPACE (promise yes : List Bool → Prop) : Prop :=
  ∃ (tm : FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool) (p : Polynomial ℕ),
    FiniteAlphabets tm ∧ DecidesInSpace tm eIn eOut p promise yes

/-- Polynomial-time computability of a function on binary strings. -/
def PolyTimeComputable (f : List Bool → List Bool) : Prop :=
  ∃ h : TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f,
    FiniteAlphabets h.tm

/-- PSPACE-hardness under polynomial-time many-one reductions: every language in
PSPACE maps into the promise, onto yes-instances exactly for its members. -/
def PSPACEHard (promise yes : List Bool → Prop) : Prop :=
  ∀ L : List Bool → Prop, InPSPACE (fun _ => True) L →
    ∃ f : List Bool → List Bool, PolyTimeComputable f ∧
      ∀ x, promise (f x) ∧ (yes (f x) ↔ L x)

def PSPACEComplete (promise yes : List Bool → Prop) : Prop :=
  InPSPACE promise yes ∧ PSPACEHard promise yes

/-- Promised instances: binary encodings of unambiguous automata. -/
def Promise (x : List Bool) : Prop :=
  ∃ I : IntegerInput,
    x = IntegerBinary.encode (WireAutomaton.integerWire I) ∧ I.Unambiguous

/-- Yes-instances: binary encodings of unambiguous universal automata. -/
def Yes (x : List Bool) : Prop :=
  ∃ I : IntegerInput,
    x = IntegerBinary.encode (WireAutomaton.integerWire I) ∧ I.Unambiguous ∧ I.Universal

/-- The problem is PSPACE-complete. -/
def UniversalityPSPACEComplete : Prop :=
  PSPACEComplete Promise Yes

/-- Decidability: one Turing machine (Mathlib's `FinTM2`, finite alphabets) that,
on the binary description of every unambiguous automaton, halts with the single
output symbol `b`, where `b = true` exactly when the automaton is universal. -/
def UniversalityDecidableByTM : Prop :=
  ∃ (tm : FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool),
    FiniteAlphabets tm ∧
    ∀ I : IntegerInput, I.Unambiguous →
      ∃ b : Bool, (b = true ↔ I.Universal) ∧
        Nonempty (TM2Outputs tm
          ((IntegerBinary.encode (WireAutomaton.integerWire I)).map eIn.symm)
          (some [eOut.symm b]))

end RegisterAutomata.PSpace
