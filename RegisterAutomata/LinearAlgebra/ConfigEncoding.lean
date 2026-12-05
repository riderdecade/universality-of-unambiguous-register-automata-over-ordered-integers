import RegisterAutomata.Dense.DenseModel
import RegisterAutomata.LinearAlgebra.TupleProjection
import RegisterAutomata.LinearAlgebra.SupportedForms
import Mathlib.Data.Finset.Sort

namespace RegisterAutomata.OrderedAtoms

abbrev ConfigLabel (q k : Nat) := Fin q × (Fin k → Fin (k+1))

def decodeValue {k : Nat} (a : Tuple k) : Fin (k+1) → Dense.Value :=
  Fin.cases none (fun j => some (a.val j))

def decodeConfig {q k : Nat} (l : ConfigLabel q k) (a : Tuple k) :
    Configuration Dense.Value q k :=
  (l.1, fun i => decodeValue a (l.2 i))

def configEquiv {q k : Nat} (e : Rat ≃o Rat) :
    Configuration Dense.Value q k ≃ Configuration Dense.Value q k where
  toFun := mapConfiguration (Dense.mapValue e)
  invFun := mapConfiguration (Dense.mapValue e.symm)
  left_inv c := by
    refine Prod.ext (by rfl) ?_
    funext i
    change Dense.mapValue e.symm (Dense.mapValue e (c.2 i)) = c.2 i
    cases c.2 i with
    | none => rfl
    | some x => exact congrArg some (e.symm_apply_apply x)
  right_inv c := by
    refine Prod.ext (by rfl) ?_
    funext i
    change Dense.mapValue e (Dense.mapValue e.symm (c.2 i)) = c.2 i
    cases c.2 i with
    | none => rfl
    | some x => exact congrArg some (e.apply_symm_apply x)

theorem decodeConfig_equivariant {q k : Nat} (l : ConfigLabel q k)
    (a : Tuple k) (e : Rat ≃o Rat) :
    decodeConfig l (tupleEquiv e a) = configEquiv e (decodeConfig l a) := by
  refine Prod.ext (by rfl) ?_
  funext i
  change decodeValue (tupleEquiv e a) (l.2 i) =
    Dense.mapValue e (decodeValue a (l.2 i))
  refine Fin.cases ?_ (fun j => ?_) (l.2 i) <;> rfl

/-- Every valuation is encoded by an increasing k-tuple and a finite label.
Repeated values and bottom are encoded explicitly; this is not an orbit partition. -/
theorem decodeConfig_surjective {q k : Nat} (c : Configuration Dense.Value q k) :
    ∃ l : ConfigLabel q k, ∃ a : Tuple k, decodeConfig l a = c := by
  classical
  let S : Finset Rat := Finset.univ.biUnion (fun i : Fin k => (c.2 i).toFinset)
  have hs : S.card ≤ k := by
    calc
      S.card ≤ ∑ i : Fin k, (c.2 i).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, 1 := by
        apply Finset.sum_le_sum
        intro i _
        cases c.2 i <;> simp
      _ = k := by simp
  let a₀ : Tuple S.card := ⟨S.orderEmbOfFin rfl, (S.orderEmbOfFin rfl).strictMono⟩
  obtain ⟨a, ha⟩ := takeTuple_surjective hs a₀
  have hval : ∀ i : Fin k, ∃ j : Fin (k+1), decodeValue a j = c.2 i := by
    intro i
    cases hv : c.2 i with
    | none => exact ⟨0, rfl⟩
    | some x =>
      have hx : x ∈ S := Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, by simp [hv]⟩
      obtain ⟨j, hj⟩ := (S.orderIsoOfFin rfl).surjective ⟨x, hx⟩
      have hjx : a₀.val j = x := congrArg Subtype.val hj
      have ha' : a.val (Fin.castLE hs j) = x := by
        have ht := congrArg (fun z : Tuple S.card => z.val j) ha
        exact ht.trans hjx
      exact ⟨(Fin.castLE hs j).succ, congrArg some ha'⟩
  choose r hr using hval
  refine ⟨(c.1, r), a, ?_⟩
  exact Prod.ext rfl (funext hr)

theorem configLabel_card (q k : Nat) :
    Fintype.card (ConfigLabel q k) = q * (k+1)^k := by
  simp [ConfigLabel]

end RegisterAutomata.OrderedAtoms
