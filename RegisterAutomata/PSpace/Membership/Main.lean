import RegisterAutomata.PSpace.Membership.Power
import RegisterAutomata.Compact.CompactWireDecision
import RegisterAutomata.PSpace.Basic

/-! Membership of unambiguous register-automaton universality in `PSPACE`. -/

namespace RegisterAutomata.PSpace.Mem

open RegisterAutomata
open RegisterAutomata.PSpace
open RegisterAutomata.PSpace.Lang
open RegisterAutomata.PSpace.Lang.Lib
open RegisterAutomata.PSpace.Lang.Examples
open RegisterAutomata.IntegerBinary RegisterAutomata.WireAutomaton RegisterAutomata.CompactWire

variable {C : Type} {μ : C → ℕ} {D : C → Prop} {R : C → ℕ}

theorem sMain {w : C → IntegerWire}
    (pf : Poly μ D (fun a => frameSize [bitsV (IntegerBinary.encode (w a))])) :
    MB μ D R (fun a => [bitsV (IntegerBinary.encode (w a))]) (body .main)
      (fun a => bitsV [modularDecisionChecked (w a)]) := by
  have v0 := vr (R := R) pf 0 (w := fun a => bitsV (IntegerBinary.encode (w a)))
    fun _ => rfl
  show MB μ D R _ mainBody _
  refine mlet (pInput v0) fun pf1 => ?_
  have p0 := vr (R := R) pf1 0 (w := fun a => encInput (w a)) fun _ => rfl
  have consts : MB μ D R _ (f0 (v 0)) (fun a => encConsts (w a).1) :=
    fld0 (x := fun a => encConsts (w a).1)
      (xs := fun a => [.nat (w a).2.1, encM (w a).2.2]) p0
  have mach : MB μ D R _ (f2 (v 0)) (fun a => encM (w a).2.2) :=
    fld2 (x := fun a => encConsts (w a).1) (y := fun a => .nat (w a).2.1)
      (z := fun a => encM (w a).2.2) (xs := fun _ => []) p0
  have trip : MB μ D R _ (f0 (f2 (v 0))) (fun a => encT (w a).2.2.1) :=
    fld0 (x := fun a => encT (w a).2.2.1)
      (xs := fun a => [encBools (w a).2.2.2.1, encTable (w a).2.2.2.2]) mach
  have k : MN μ D R _ (f1 (f0 (f2 (v 0)))) (fun a => (w a).2.2.1.2.1) :=
    fld1 (x := fun a => .nat (w a).2.2.1.1) (y := fun a => .nat (w a).2.2.1.2.1)
      (xs := fun a => [.nat (w a).2.2.1.2.2]) trip
  have table : MB μ D R _ (f2 (f2 (v 0))) (fun a => encTable (w a).2.2.2.2) :=
    fld2 (x := fun a => encT (w a).2.2.1) (y := fun a => encBools (w a).2.2.2.1)
      (z := fun a => encTable (w a).2.2.2.2) (xs := fun _ => []) mach
  have budget := measures_table (fun a => (w a).2.2.2.2) table
  have check := mle k (mmul (mN 2 pf1) budget)
  set D' : C → Prop := fun a => D a ∧
    (w a).2.2.1.2.1 ≤ 2 * tableBudget (w a).2.2.2.2 with hD'
  have small : Poly μ D' (fun a => (w a).2.2.1.2.1) := by
    have pt : Poly μ D (fun a => V.size (encTable (w a).2.2.2.2)) := table.vsize
    refine ((Poly.const 2).mul (pt.restrict fun _ h => h.1)).mono fun a ha => ?_
    exact ha.2.trans (Nat.mul_le_mul_left 2 (tableBudget_le _))
  have yes : MP μ D' R (fun a => [encInput (w a), bitsV (IntegerBinary.encode (w a))])
      (letE (c1 .radius (f0 (v 0)))
        (c1 .decision
          (list3
            (list3 (succE (addX (v 0) (v 0))) (v 0) (c2 .anchors (v 0) (f0 (v 1))))
            (f1 (v 1)) (f2 (v 1)))))
      (fun a => modularDecision (w a) = true) := by
    have consts' := res consts (D' := D') fun _ h => h.1
    refine mlet (pRadius consts') fun pf2 => ?_
    have r0 := vr (R := R) pf2 0 (w := fun a => .nat (coreRadius (w a).1)) fun _ => rfl
    have p1 := vr (R := R) pf2 1 (w := fun a => encInput (w a)) fun _ => rfl
    have consts1 : MB μ D' R _ (f0 (v 1)) (fun a => encConsts (w a).1) :=
      fld0 (x := fun a => encConsts (w a).1)
        (xs := fun a => [.nat (w a).2.1, encM (w a).2.2]) p1
    have alpha : MN μ D' R _ (f1 (v 1)) (fun a => (w a).2.1) :=
      fld1 (x := fun a => encConsts (w a).1) (y := fun a => .nat (w a).2.1)
        (xs := fun a => [encM (w a).2.2]) p1
    have mach1 : MB μ D' R _ (f2 (v 1)) (fun a => encM (w a).2.2) :=
      fld2 (x := fun a => encConsts (w a).1) (y := fun a => .nat (w a).2.1)
        (z := fun a => encM (w a).2.2) (xs := fun _ => []) p1
    have spec := mlist3 (msucc (madd r0 r0)) r0 (pAnchors r0 consts1)
    have args := mlist3 spec alpha mach1
    have full : MB μ D' R _ (list3
        (list3 (succE (addX (v 0) (v 0))) (v 0) (c2 .anchors (v 0) (f0 (v 1))))
        (f1 (v 1)) (f2 (v 1))) (fun a => encW (integerArgs (w a))) :=
      args.congr fun a _ => by
        have e : coreRadius (w a).1 + coreRadius (w a).1 + 1 =
            2 * coreRadius (w a).1 + 1 := by omega
        simp only [encW, encSpec, integerArgs, coreWire, e]
    exact pDecision full small
  have out := mite (p := fun a => (w a).2.2.1.2.1 ≤ 2 * tableBudget (w a).2.2.2.2)
    check yes (mN 0 (pf1.restrict fun _ h => h.1))
  refine (mlist1 out).congr fun a _ => ?_
  have key : (if (w a).2.2.1.2.1 ≤ 2 * tableBudget (w a).2.2.2.2 then
        V.nat (if modularDecision (w a) = true then 1 else 0) else V.nat 0) =
      V.nat (if modularDecisionChecked (w a) = true then 1 else 0) := by
    unfold modularDecisionChecked registerPrecheck
    by_cases h : (w a).2.2.1.2.1 ≤ 2 * tableBudget (w a).2.2.2.2
    · simp [h]
    · simp [h]
  rw [key]
  rfl

/-- The decider runs in polynomial space on every encoding. -/
theorem decider_space :
    ∃ p : Polynomial ℕ, ∀ w : IntegerWire, ∃ t sp,
      Eval Dec [] (.call Dec.main [.lit (bitsV (IntegerBinary.encode w))])
        (bitsV [modularDecisionChecked w]) t sp ∧
      sp ≤ p.eval (IntegerBinary.encode w).length := by
  have bsize : ∀ x : List Bool, V.size (bitsV x) ≤ 2 + 2 * x.length :=
    fun x => size_encBools x
  have pf : Poly (fun w : IntegerWire => (IntegerBinary.encode w).length)
      (fun _ => True) (fun w => frameSize [bitsV (IntegerBinary.encode w)]) := by
    refine (((Poly.const 2).mul Poly.measure).add (Poly.const 4)).mono fun w _ => ?_
    have := bsize (IntegerBinary.encode w)
    simp only [frameSize, List.length_cons, List.length_nil, sizeCons, sizeNil]
    omega
  have main := sMain (C := IntegerWire) (R := fun _ => 0) (w := id) pf
  obtain ⟨S, ⟨c, d, hS⟩, run⟩ := main.run
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ d + 2 * Polynomial.X + 3, fun w => ?_⟩
  obtain ⟨T, h⟩ := run w trivial
  have hm := EvalB.main (P := Dec) h rfl
  obtain ⟨t, sp, he, _, hsp⟩ := hm
  refine ⟨t, sp, ⟨Dec_allowed, he⟩, ?_⟩
  have h1 := hS w trivial
  have h2 := bsize (IntegerBinary.encode w)
  have e : (Polynomial.C c * (Polynomial.X + 1) ^ d + 2 * Polynomial.X + 3 :
      Polynomial ℕ).eval (IntegerBinary.encode w).length =
      c * ((IntegerBinary.encode w).length + 1) ^ d +
        2 * (IntegerBinary.encode w).length + 3 := by
    simp
  rw [e]
  simp only [id_eq, Nat.add_zero] at hsp h1 h2
  exact hsp.trans (by omega)

/-- Universality of unambiguous register automata over the ordered integers
with constants and guessing is in `PSPACE`. -/
theorem inPSPACE : InPSPACE Promise Yes := by
  obtain ⟨p, hp⟩ := decider_space
  refine inPSPACE_of_al Dec p Promise Yes fun x hx => ?_
  obtain ⟨I, rfl, hu⟩ := hx
  obtain ⟨t, sp, he, hsp⟩ := hp (integerWire I)
  refine ⟨modularDecisionChecked (integerWire I), t, sp, ?_, he, hsp⟩
  rw [(promise_yes_iff I hu).2]
  exact modularDecisionChecked_correct I hu

end RegisterAutomata.PSpace.Mem
