import RegisterAutomata.PSpace.Hardness.Correct

namespace RegisterAutomata.PSpace.Hard.Bits

open Turing
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (tm : FinTM2) [∀ k, Fintype (tm.Γ k)]

/-! The definitions below deliberately spell out the nested finite loops in the
same order as `WireAutomaton.integerWire`: constants, source control, input
letter, target control, and postfix guard instructions.  The encoder compiles these
loops; this file proves that their result is exactly the binary encoding. -/

def constantsLoop : List WireAutomaton.SignedConstant :=
  List.ofFn fun j : Fin (Automaton.G tm) =>
    WireAutomaton.signedConstant (Automaton.constants tm j)

def finalLoop (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)
    {P : ℕ} (x : List Bool) (hn : x.length ≤ P) : List Bool :=
  List.ofFn fun source : Fin (Automaton.Q tm P) =>
    (Automaton.reducedAutomaton tm eIn eOut P x hn).final source

def guardLoop (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)
    {P : ℕ} (x : List Bool) (hn : x.length ≤ P) : WireAutomaton.Table :=
  List.ofFn fun source : Fin (Automaton.Q tm P) =>
    List.ofFn fun letter : Fin 1 =>
      List.ofFn fun target : Fin (Automaton.Q tm P) =>
        PostfixGuard.compile PostfixGuard.slots
          ((Automaton.reducedAutomaton tm eIn eOut P x hn).guard source letter target)

def reducedWire (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)
    (P : ℕ) (x : List Bool) (hn : x.length ≤ P) : WireAutomaton.IntegerWire :=
  (constantsLoop tm, 1,
    ((Automaton.Q tm P, Automaton.R tm P,
      (Automaton.reducedAutomaton tm eIn eOut P x hn).initial.val),
      finalLoop tm eIn eOut x hn,
      guardLoop tm eIn eOut x hn))

def redBits (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)
    (p : Polynomial ℕ) (yes : List Bool → Prop)
    (hdec : PSpace.DecidesInSpace tm eIn eOut p (fun _ => True) yes)
    (x : List Bool) : List Bool :=
  let P := p.eval x.length
  let hn := Automaton.input_length_le_bound tm eIn eOut p yes hdec x
  IntegerBinary.integer.write (reducedWire tm eIn eOut P x hn)

theorem reducedWire_eq_integerWire
    (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)
    (P : ℕ) (x : List Bool) (hn : x.length ≤ P) :
    reducedWire tm eIn eOut P x hn =
      WireAutomaton.integerWire
        { alphabetSize := 1
          controlSize := Automaton.Q tm P
          registerCount := Automaton.R tm P
          namedConstantCount := Automaton.G tm
          alphabet_nonempty := by omega
          constants := Automaton.constants tm
          zeroName := Automaton.zeroCode tm
          zeroName_value := rfl
          automaton := Automaton.reducedAutomaton tm eIn eOut P x hn } := by
  rfl

theorem redBits_eq_encode
    (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)
    (p : Polynomial ℕ) (yes : List Bool → Prop)
    (hdec : PSpace.DecidesInSpace tm eIn eOut p (fun _ => True) yes)
    (x : List Bool) :
    redBits tm eIn eOut p yes hdec x =
      IntegerBinary.encode (WireAutomaton.integerWire
        (Automaton.red tm eIn eOut p yes hdec x)) := by
  unfold redBits Automaton.red IntegerBinary.encode
  dsimp only
  rw [reducedWire_eq_integerWire]

end

end RegisterAutomata.PSpace.Hard.Bits
