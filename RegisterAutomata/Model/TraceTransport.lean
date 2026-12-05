import RegisterAutomata.Model.Lemmas

namespace RegisterAutomata

theorem Term.eval_mem {α : Type} {k c : Nat} (P : α → Prop)
    (constants : Fin c → α) (input : α) (old new : Fin k → α)
    (hc : ∀ i, P (constants i)) (hi : P input)
    (ho : ∀ i, P (old i)) (hn : ∀ i, P (new i)) (t : Term k c) :
    P (t.eval constants input old new) := by
  cases t with
  | input => exact hi
  | old i => exact ho i
  | new i => exact hn i
  | constant i => exact hc i

/-- The map only needs to preserve the finite carrier actually used by a run.
There is no assumed order embedding of the full dense domain into the integers. -/
theorem Guard.eval_map_iff_on {α β : Type} [LT α] [LT β] {k c : Nat}
    (P : α → Prop) (f : α → β)
    (hinj : ∀ x y, P x → P y → f x = f y → x = y)
    (hlt : ∀ x y, P x → P y → (f x < f y ↔ x < y))
    (constants : Fin c → α) (input : α) (old new : Fin k → α)
    (hc : ∀ i, P (constants i)) (hi : P input)
    (ho : ∀ i, P (old i)) (hn : ∀ i, P (new i)) (g : Guard k c) :
    g.eval (f ∘ constants) (f input) (f ∘ old) (f ∘ new) ↔
      g.eval constants input old new := by
  have hm := Term.eval_mem P constants input old new hc hi ho hn
  induction g with
  | truth => rfl
  | equal s t =>
    simp only [Guard.eval, Term.eval_map]
    exact ⟨hinj _ _ (hm s) (hm t), congrArg f⟩
  | less s t =>
    simp only [Guard.eval, Term.eval_map]
    exact hlt _ _ (hm s) (hm t)
  | neg g ih => exact not_congr ih
  | conj g h ihg ihh => exact and_congr ihg ihh

theorem step_map_iff_on {α β : Type} [LT α] [LT β] {a q k c : Nat}
    (A : Automaton a q k c) (P : α → Prop) (f : α → β)
    (hinj : ∀ x y, P x → P y → f x = f y → x = y)
    (hlt : ∀ x y, P x → P y → (f x < f y ↔ x < y))
    (constants : Fin c → α) (hc : ∀ i, P (constants i))
    (s t : Configuration α q k) (x : Letter α a)
    (hs : ∀ i, P (s.2 i)) (ht : ∀ i, P (t.2 i)) (hx : P x.2) :
    Step A (f ∘ constants) (mapConfiguration f s) (mapLetter f x) (mapConfiguration f t) ↔
      Step A constants s x t :=
  Guard.eval_map_iff_on P f hinj hlt constants x.2 s.2 t.2 hc hx hs ht
    (A.guard s.1 x.1 t.1)

theorem Run.map_on {α β : Type} [LT α] [LT β] {a q k c : Nat}
    {A : Automaton a q k c} {constants : Fin c → α}
    {s last : Configuration α q k} {word : List (Letter α a)}
    {trace : List (Configuration α q k)} (h : Run A constants s word trace last)
    (P : α → Prop) (f : α → β)
    (hinj : ∀ x y, P x → P y → f x = f y → x = y)
    (hlt : ∀ x y, P x → P y → (f x < f y ↔ x < y))
    (hc : ∀ i, P (constants i))
    (hs : ∀ i, P (s.2 i))
    (hw : ∀ x ∈ word, P x.2)
    (ht : ∀ t ∈ trace, ∀ i, P (t.2 i)) :
    Run A (f ∘ constants) (mapConfiguration f s) (word.map (mapLetter f))
      (trace.map (mapConfiguration f)) (mapConfiguration f last) := by
  revert hs hw ht
  induction h with
  | nil s =>
    intro _ _ _
    exact .nil _
  | @cons s t last x word trace hstep hrun ih =>
    intro hs hw ht
    have htm : ∀ i, P (t.2 i) := ht t (List.mem_cons_self ..)
    have hxm : P x.2 := hw x (List.mem_cons_self ..)
    apply Run.cons ((step_map_iff_on A P f hinj hlt constants hc s t x hs htm hxm).mpr hstep)
    exact ih htm (fun y hy => hw y (List.mem_cons_of_mem _ hy))
      (fun u hu => ht u (List.mem_cons_of_mem _ hu))

theorem acceptingTrace_map_on {α β : Type} [LT α] [LT β] {a q k c : Nat}
    {A : Automaton a q k c} {constants : Fin c → α} {initialValue : α}
    {word : List (Letter α a)} {trace : List (Configuration α q k)}
    (h : AcceptingTrace A constants initialValue word trace)
    (P : α → Prop) (f : α → β)
    (hinj : ∀ x y, P x → P y → f x = f y → x = y)
    (hlt : ∀ x y, P x → P y → (f x < f y ↔ x < y))
    (hc : ∀ i, P (constants i)) (hi : P initialValue)
    (hw : ∀ x ∈ word, P x.2)
    (ht : ∀ t ∈ trace, ∀ i, P (t.2 i)) :
    AcceptingTrace A (f ∘ constants) (f initialValue) (word.map (mapLetter f))
      (trace.map (mapConfiguration f)) := by
  obtain ⟨last, hrun, hfinal⟩ := h
  exact ⟨mapConfiguration f last,
    hrun.map_on P f hinj hlt hc (fun _ => hi) hw ht, hfinal⟩

theorem mapConfiguration_injective_on {α β : Type} {q k : Nat}
    (P : α → Prop) (f : α → β)
    (hinj : ∀ x y, P x → P y → f x = f y → x = y)
    {s t : Configuration α q k} (hs : ∀ i, P (s.2 i)) (ht : ∀ i, P (t.2 i))
    (h : mapConfiguration f s = mapConfiguration f t) : s = t := by
  apply Prod.ext
  · exact congrArg (fun x : Configuration β q k => x.1) h
  · funext i
    exact hinj _ _ (hs i) (ht i) (congrArg (fun u => u.2 i) h)

theorem trace_map_injective_on {α β : Type} {q k : Nat}
    (P : α → Prop) (f : α → β)
    (hinj : ∀ x y, P x → P y → f x = f y → x = y)
    {s t : List (Configuration α q k)}
    (hs : ∀ u ∈ s, ∀ i, P (u.2 i)) (ht : ∀ u ∈ t, ∀ i, P (u.2 i))
    (h : s.map (mapConfiguration f) = t.map (mapConfiguration f)) : s = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons u us => cases h
  | cons u us ih =>
    cases t with
    | nil => cases h
    | cons v vs =>
      have he := List.cons.inj h
      have huv : u = v := mapConfiguration_injective_on P f hinj
        (hs u (List.mem_cons_self ..)) (ht v (List.mem_cons_self ..)) he.1
      have huv_tail : us = vs := ih
        (fun w hw => hs w (List.mem_cons_of_mem _ hw))
        (fun w hw => ht w (List.mem_cons_of_mem _ hw)) he.2
      exact congrArg₂ List.cons huv huv_tail

end RegisterAutomata
