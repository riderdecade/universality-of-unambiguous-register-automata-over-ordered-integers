import RegisterAutomata.Model.Lemmas

namespace RegisterAutomata

theorem mapConfiguration_injective {α β : Type} {q k : Nat}
    (f : α → β) (hf : Function.Injective f) :
    Function.Injective (@mapConfiguration α β q k f) := by
  intro s t h
  apply Prod.ext
  · exact congrArg (fun z : Configuration β q k => z.1) h
  · funext i
    exact hf (congrArg (fun z => z.2 i) h)

theorem list_map_eq_self_iff {α : Type} (f : α → α) (xs : List α) :
    xs.map f = xs ↔ ∀ x ∈ xs, f x = x := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.cons.injEq, List.mem_cons,
      forall_eq_or_imp, ih]

/-- Unambiguity fixes the entire actual valuation trace under any guard-preserving
    injective map that fixes the word, constants and initialization. This is not
    an existence assertion for such maps. -/
theorem acceptingTrace_fixed {α : Type} [LT α] {a q k c : Nat}
    {A : Automaton a q k c} {constants : Fin c → α} {initialValue : α}
    (hu : Unambiguous A constants initialValue)
    {word : List (Letter α a)} {trace : List (Configuration α q k)}
    (hr : AcceptingTrace A constants initialValue word trace)
    (f : α → α) (hf : Function.Injective f)
    (hlt : ∀ x y, f x < f y ↔ x < y)
    (hc : ∀ i, f (constants i) = constants i)
    (hi : f initialValue = initialValue)
    (hw : ∀ x ∈ word, f x.2 = x.2) :
    trace.map (mapConfiguration f) = trace := by
  have hconst : f ∘ constants = constants := funext hc
  have hword : word.map (mapLetter f) = word := by
    apply (list_map_eq_self_iff _ _).mpr
    intro x hx
    exact Prod.ext rfl (hw x hx)
  have hm := acceptingTrace_map hr f hf hlt
  rw [hconst, hi, hword] at hm
  exact hu word _ _ hm hr

theorem acceptingTrace_values_fixed {α : Type} [LT α] {a q k c : Nat}
    {A : Automaton a q k c} {constants : Fin c → α} {initialValue : α}
    (hu : Unambiguous A constants initialValue)
    {word : List (Letter α a)} {trace : List (Configuration α q k)}
    (hr : AcceptingTrace A constants initialValue word trace)
    (f : α → α) (hf : Function.Injective f)
    (hlt : ∀ x y, f x < f y ↔ x < y)
    (hc : ∀ i, f (constants i) = constants i)
    (hi : f initialValue = initialValue)
    (hw : ∀ x ∈ word, f x.2 = x.2)
    (s : Configuration α q k) (hs : s ∈ trace) (i : Fin k) :
    f (s.2 i) = s.2 i := by
  have ht := acceptingTrace_fixed hu hr f hf hlt hc hi hw
  have he := (list_map_eq_self_iff _ _).mp ht s hs
  exact congrArg (fun z => z.2 i) he

/-- Every accepting-run value belongs to any set whose complement can be moved
    while fixing the complete word. The map-existence premise must be proved
    for the actual data domain before this lemma supplies an anchoring theorem. -/
theorem acceptingTrace_anchored_of_movable {α : Type} [LT α] {a q k c : Nat}
    {A : Automaton a q k c} {constants : Fin c → α} {initialValue : α}
    (hu : Unambiguous A constants initialValue)
    {word : List (Letter α a)} {trace : List (Configuration α q k)}
    (hr : AcceptingTrace A constants initialValue word trace)
    (anchors : Set α)
    (move : ∀ z, z ∉ anchors → ∃ f : α → α,
      Function.Injective f ∧ (∀ x y, f x < f y ↔ x < y) ∧
      (∀ i, f (constants i) = constants i) ∧ f initialValue = initialValue ∧
      (∀ x ∈ word, f x.2 = x.2) ∧ f z ≠ z)
    (s : Configuration α q k) (hs : s ∈ trace) (i : Fin k) :
    s.2 i ∈ anchors := by
  by_contra hz
  obtain ⟨f, hf, hlt, hc, hi, hw, hmove⟩ := move (s.2 i) hz
  exact hmove (acceptingTrace_values_fixed hu hr f hf hlt hc hi hw s hs i)

end RegisterAutomata
