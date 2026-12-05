import RegisterAutomata.Model.UnusedGuess
import RegisterAutomata.Wire.WireIntegerDecision
import RegisterAutomata.Compact.CompactStreamDecision

/-! A uniform raw-table size precheck. It scans only the original guard table,
not the expanded compact state space. Rejection is sound on unambiguous inputs. -/
namespace RegisterAutomata.WireAutomaton
open scoped BigOperators

def rowBudget (row : List Program) : Nat := (row.map List.length).sum
def stateBudget (row : List (List Program)) : Nat := (row.map rowBudget).sum
def tableBudget (table : Table) : Nat := (table.map stateBudget).sum

theorem budget_sum_primrec : Primrec (fun l : List Nat => l.sum) := by
  have hstep : Primrec₂ (fun (_ : List Nat) (p : Nat × Nat) => p.1+p.2) :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const 0) hstep

theorem rowBudget_primrec : Primrec rowBudget :=
  budget_sum_primrec.comp (Primrec.list_map Primrec.id (Primrec.list_length.comp Primrec.snd))

theorem stateBudget_primrec : Primrec stateBudget :=
  budget_sum_primrec.comp (Primrec.list_map Primrec.id (rowBudget_primrec.comp Primrec.snd))

theorem tableBudget_primrec : Primrec tableBudget :=
  budget_sum_primrec.comp (Primrec.list_map Primrec.id (stateBudget_primrec.comp Primrec.snd))

theorem tableBudget_encode {a q k c : Nat} (A : Automaton a q k c) :
    tableBudget (encodeTable A) = ∑ p : Fin q, ∑ x : Fin a, ∑ t : Fin q,
      (PostfixGuard.compile PostfixGuard.slots (A.guard p x t)).length := by
  simp [tableBudget,stateBudget,rowBudget,encodeTable,List.sum_ofFn,Function.comp_def]

theorem guard_length_le_budget {a q k c : Nat} (A : Automaton a q k c)
    (p t : Fin q) (x : Fin a) :
    (PostfixGuard.compile PostfixGuard.slots (A.guard p x t)).length ≤ tableBudget (encodeTable A) := by
  rw [tableBudget_encode]
  calc
    _ ≤ ∑ t' : Fin q, (PostfixGuard.compile PostfixGuard.slots (A.guard p x t')).length :=
      Finset.single_le_sum
        (f := fun t' : Fin q => (PostfixGuard.compile PostfixGuard.slots (A.guard p x t')).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    _ ≤ ∑ x' : Fin a, ∑ t' : Fin q,
        (PostfixGuard.compile PostfixGuard.slots (A.guard p x' t')).length :=
      Finset.single_le_sum
        (f := fun x' : Fin a => ∑ t' : Fin q,
          (PostfixGuard.compile PostfixGuard.slots (A.guard p x' t')).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    _ ≤ _ := Finset.single_le_sum
      (f := fun p' : Fin q => ∑ x' : Fin a, ∑ t' : Fin q,
        (PostfixGuard.compile PostfixGuard.slots (A.guard p' x' t')).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)

def registerPrecheck (m : Machine) : Bool := decide (m.1.2.1 ≤ 2*tableBudget m.2.2)

theorem registerPrecheck_primrec : Primrec registerPrecheck := by
  have hk : Primrec (fun m : Machine => m.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have ht : Primrec (fun m : Machine => tableBudget m.2.2) :=
    tableBudget_primrec.comp (Primrec.snd.comp Primrec.snd)
  exact (Primrec.nat_le.comp hk (Primrec.nat_mul.comp (Primrec.const 2) ht)).decide

theorem universal_registerPrecheck (I : IntegerInput) (hu : I.Unambiguous) (hU : I.Universal) :
    registerPrecheck (encodeSource I.automaton) = true := by
  obtain ⟨p,hp⟩ := UnusedGuess.universal_guard_register_bound I hu hU PostfixGuard.slots
  have hb := guard_length_le_budget I.automaton I.automaton.initial p ⟨0,I.alphabet_nonempty⟩
  apply decide_eq_true_eq.mpr
  change I.registerCount ≤ 2*tableBudget (encodeTable I.automaton)
  omega

theorem rejected_not_universal (I : IntegerInput) (hu : I.Unambiguous)
    (hr : registerPrecheck (encodeSource I.automaton) = false) : ¬ I.Universal := by
  intro hU
  have := universal_registerPrecheck I hu hU
  simp [hr] at this

end RegisterAutomata.WireAutomaton

namespace RegisterAutomata

def IntegerInput.decideCompactChecked (I : IntegerInput) : Bool :=
  if WireAutomaton.registerPrecheck (WireAutomaton.encodeSource I.automaton) then I.decideCompact else false

theorem IntegerInput.decideCompactChecked_correct (I : IntegerInput) (hu : I.Unambiguous) :
    I.decideCompactChecked = true ↔ I.Universal := by
  cases hp : WireAutomaton.registerPrecheck (WireAutomaton.encodeSource I.automaton) with
  | false =>
      simp only [decideCompactChecked,hp,Bool.false_eq_true,if_false]
      exact iff_false_intro (WireAutomaton.rejected_not_universal I hu hp) |>.symm
  | true => simpa only [decideCompactChecked,hp,if_true] using I.decideCompact_correct hu

end RegisterAutomata
