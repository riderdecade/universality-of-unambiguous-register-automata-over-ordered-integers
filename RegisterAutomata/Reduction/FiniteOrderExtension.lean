import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Rat.Floor

namespace RegisterAutomata

noncomputable section

/-- Back-and-forth beginning at a specified finite partial isomorphism.
This extends Mathlib's empty-start construction without assuming an extension. -/
theorem partial_order_iso_extension
    {A B : Type*} [LinearOrder A] [LinearOrder B]
    [Countable A] [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A] [Nonempty A]
    [Countable B] [DenselyOrdered B] [NoMinOrder B] [NoMaxOrder B] [Nonempty B]
    (p : Order.PartialIso A B) :
    ∃ e : A ≃o B, ∀ a b, (a,b) ∈ p.val → e a = b := by
  classical
  cases nonempty_encodable A
  cases nonempty_encodable B
  let C : A ⊕ B → Order.Cofinal (Order.PartialIso A B) := fun x =>
    Sum.recOn x (Order.PartialIso.definedAtLeft B) (Order.PartialIso.definedAtRight A)
  let I : Order.Ideal (Order.PartialIso A B) := Order.idealOfCofinals p C
  let F a := Order.PartialIso.funOfIdeal a I
    (Order.cofinal_meets_idealOfCofinals p C (Sum.inl a))
  let G b := Order.PartialIso.invOfIdeal b I
    (Order.cofinal_meets_idealOfCofinals p C (Sum.inr b))
  let e : A ≃o B := OrderIso.ofCmpEqCmp (fun a => (F a).val) (fun b => (G b).val)
    (by
      intro a b
      rcases (F a).prop with ⟨f, hf, ha⟩
      rcases (G b).prop with ⟨g, hg, hb⟩
      rcases I.directed _ hf _ hg with ⟨m, _, fm, gm⟩
      exact m.prop (a, _) (fm ha) (_, b) (gm hb))
  refine ⟨e, ?_⟩
  intro a b hab
  rcases (F a).prop with ⟨f, hf, ha⟩
  have hp : p ∈ I := Order.mem_idealOfCofinals p C
  rcases I.directed _ hf _ hp with ⟨m, _, fm, pm⟩
  have hc := m.prop (a, (F a).val) (fm ha) (a,b) (pm hab)
  have hEq : (F a).val = b := by
    apply (cmp_eq_eq_iff _ _).mp
    exact hc.symm.trans (cmp_self_eq_eq a)
  exact hEq

/-- Any two finite strictly increasing tuples in countable dense orders without
endpoints belong to the same order-isomorphism orbit. -/
theorem finite_increasing_tuple_extension
    {A B : Type*} [LinearOrder A] [LinearOrder B]
    [Countable A] [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A] [Nonempty A]
    [Countable B] [DenselyOrdered B] [NoMinOrder B] [NoMaxOrder B] [Nonempty B]
    {n : Nat} (a : Fin n → A) (b : Fin n → B)
    (ha : StrictMono a) (hb : StrictMono b) :
    ∃ e : A ≃o B, ∀ i, e (a i) = b i := by
  classical
  let s : Finset (A × B) := Finset.univ.image (fun i => (a i,b i))
  have hs : ∀ p ∈ s, ∀ q ∈ s,
      cmp p.1 q.1 = cmp p.2 q.2 := by
    intro p hp q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    rcases lt_trichotomy i j with h | h | h
    · rw [(cmp_eq_lt_iff _ _).mpr (ha h), (cmp_eq_lt_iff _ _).mpr (hb h)]
    · subst j
      simp only [cmp_self_eq_eq]
    · rw [(cmp_eq_gt_iff _ _).mpr (ha h), (cmp_eq_gt_iff _ _).mpr (hb h)]
  obtain ⟨e, he⟩ := partial_order_iso_extension (⟨s, hs⟩ : Order.PartialIso A B)
  refine ⟨e, fun i => he (a i) (b i) ?_⟩
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

/-- The rational specialization used to transport any finite interlaced frame. -/
theorem rational_finite_increasing_extension {n : Nat}
    (a b : Fin n → Rat) (ha : StrictMono a) (hb : StrictMono b) :
    ∃ e : Rat ≃o Rat, ∀ i, e (a i) = b i :=
  finite_increasing_tuple_extension a b ha hb

end
end RegisterAutomata
