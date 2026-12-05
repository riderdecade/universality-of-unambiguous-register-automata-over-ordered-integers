import RegisterAutomata.Dense.DenseModel
import Mathlib.Data.Set.Finite.Basic

namespace RegisterAutomata.Dense

attribute [local instance] valueLT

def Live {a q k : Nat} (A : Automaton a q k 0) (st : Configuration Value q k) : Prop :=
  ∃ word : List (Letter Rat a), ∃ trace last,
    Run A noConstants st (inputWord word) trace last ∧ A.final last.1 = true

def Reachable {a q k : Nat} (A : Automaton a q k 0) (word : List (Letter Rat a))
    (st : Configuration Value q k) : Prop :=
  ∃ trace, Run A noConstants (A.initial, fun _ => none) (inputWord word) trace st

theorem append_run {α : Type} [LT α] {a q k c : Nat}
    {A : Automaton a q k c} {cs : Fin c → α}
    {start middle last : Configuration α q k} {left right : List (Letter α a)}
    {lt rt : List (Configuration α q k)}
    (hl : Run A cs start left lt middle) (hr : Run A cs middle right rt last) :
    Run A cs start (left ++ right) (lt ++ rt) last := by
  induction hl with
  | nil => exact hr
  | cons hs _ ih => exact .cons hs (ih hr)

theorem live_prefix_unique {a q k : Nat} {A : Automaton a q k 0}
    (hu : Unambiguous A) (word : List (Letter Rat a))
    (st : Configuration Value q k) (hlive : Live A st)
    (t₁ t₂ : List (Configuration Value q k))
    (h₁ : Run A noConstants (A.initial, fun _ => none) (inputWord word) t₁ st)
    (h₂ : Run A noConstants (A.initial, fun _ => none) (inputWord word) t₂ st) : t₁ = t₂ := by
  obtain ⟨suffix, tail, last, htail, hf⟩ := hlive
  have acc (t) (h : Run A noConstants (A.initial, fun _ => none) (inputWord word) t st) :
      AcceptingTrace A (word ++ suffix) (t ++ tail) := by
    refine ⟨last, ?_, hf⟩
    simpa only [inputWord, List.map_append] using append_run h htail
  exact List.append_cancel_right (hu _ _ _ (acc t₁ h₁) (acc t₂ h₂))

theorem run_last_unique {α : Type} [LT α] {a q k c : Nat}
    {A : Automaton a q k c} {cs : Fin c → α}
    {start last₁ last₂ : Configuration α q k} {word : List (Letter α a)}
    {trace : List (Configuration α q k)}
    (h₁ : Run A cs start word trace last₁) (h₂ : Run A cs start word trace last₂) : last₁ = last₂ := by
  induction h₁ with
  | nil => cases h₂; rfl
  | cons _ _ ih => cases h₂ with | cons _ ht => exact ih ht

theorem live_predecessor {a q k : Nat} {A : Automaton a q k 0}
    {st target : Configuration Value q k} (x : Letter Rat a)
    (hs : Step A noConstants st (mapLetter some x) target) (ht : Live A target) : Live A st := by
  obtain ⟨word, trace, last, hr, hf⟩ := ht
  exact ⟨x :: word, target :: trace, last, .cons hs hr, hf⟩

theorem reachable_predecessor_unique {a q k : Nat} {A : Automaton a q k 0}
    (hu : Unambiguous A) (word : List (Letter Rat a)) (x : Letter Rat a)
    (target : Configuration Value q k) (hlive : Live A target)
    (p₁ p₂ : Configuration Value q k)
    (hr₁ : Reachable A word p₁) (hr₂ : Reachable A word p₂)
    (hs₁ : Step A noConstants p₁ (mapLetter some x) target)
    (hs₂ : Step A noConstants p₂ (mapLetter some x) target) : p₁ = p₂ := by
  obtain ⟨t₁, h₁⟩ := hr₁
  obtain ⟨t₂, h₂⟩ := hr₂
  have ext₁ : Run A noConstants (A.initial, fun _ => none)
      (inputWord (word ++ [x])) (t₁ ++ [target]) target := by
    simpa only [inputWord, List.map_append, List.map_cons, List.map_nil] using
      append_run h₁ (.cons hs₁ (.nil target))
  have ext₂ : Run A noConstants (A.initial, fun _ => none)
      (inputWord (word ++ [x])) (t₂ ++ [target]) target := by
    simpa only [inputWord, List.map_append, List.map_cons, List.map_nil] using
      append_run h₂ (.cons hs₂ (.nil target))
  have heq := List.append_cancel_right (live_prefix_unique hu _ target hlive _ _ ext₁ ext₂)
  rw [heq] at h₁
  exact run_last_unique h₁ h₂

theorem reachable_predecessors_finite {a q k : Nat} {A : Automaton a q k 0}
    (hu : Unambiguous A) (word : List (Letter Rat a)) (x : Letter Rat a)
    (target : Configuration Value q k) (hlive : Live A target) :
    Set.Finite {p : Configuration Value q k | Reachable A word p ∧
      Step A noConstants p (mapLetter some x) target} := by
  apply Set.Subsingleton.finite
  intro p hp r hr
  exact reachable_predecessor_unique hu word x target hlive p r hp.1 hr.1 hp.2 hr.2

theorem run_map_automorphism {a q k : Nat} {A : Automaton a q k 0}
    {start last : Configuration Value q k} {word : List (Letter Rat a)}
    {trace : List (Configuration Value q k)}
    (hr : Run A noConstants start (inputWord word) trace last) (e : Rat ≃o Rat) :
    Run A noConstants (mapConfiguration (mapValue e) start)
      (inputWord (word.map (mapLetter e))) (trace.map (mapConfiguration (mapValue e)))
      (mapConfiguration (mapValue e) last) := by
  have hc : mapValue e ∘ noConstants = noConstants := funext fun i => Fin.elim0 i
  have hw : (inputWord word).map (mapLetter (mapValue e)) = inputWord (word.map (mapLetter e)) := by
    simp only [inputWord, List.map_map]
    rfl
  simpa only [hc, hw] using hr.map (mapValue e) (mapValue_injective e) (mapValue_lt_iff e)

theorem mapConfiguration_inverse {q k : Nat} (e : Rat ≃o Rat)
    (st : Configuration Value q k) :
    mapConfiguration (mapValue e.symm) (mapConfiguration (mapValue e) st) = st := by
  apply Prod.ext
  · rfl
  · funext i
    change mapValue e.symm (mapValue e (st.2 i)) = st.2 i
    cases h : st.2 i <;> simp [mapValue]

theorem live_map {a q k : Nat} {A : Automaton a q k 0}
    {st : Configuration Value q k} (h : Live A st) (e : Rat ≃o Rat) :
    Live A (mapConfiguration (mapValue e) st) := by
  obtain ⟨word, trace, last, hr, hf⟩ := h
  exact ⟨word.map (mapLetter e), trace.map (mapConfiguration (mapValue e)),
    mapConfiguration (mapValue e) last, run_map_automorphism hr e, hf⟩

theorem live_map_iff {a q k : Nat} {A : Automaton a q k 0}
    (st : Configuration Value q k) (e : Rat ≃o Rat) :
    Live A (mapConfiguration (mapValue e) st) ↔ Live A st := by
  constructor
  · intro h
    simpa only [mapConfiguration_inverse] using live_map h e.symm
  · intro h; exact live_map h e

theorem reachable_map {a q k : Nat} {A : Automaton a q k 0}
    {word : List (Letter Rat a)} {st : Configuration Value q k}
    (h : Reachable A word st) (e : Rat ≃o Rat) :
    Reachable A (word.map (mapLetter e)) (mapConfiguration (mapValue e) st) := by
  obtain ⟨trace, hr⟩ := h
  refine ⟨trace.map (mapConfiguration (mapValue e)), ?_⟩
  simpa [mapConfiguration, Function.comp_def] using run_map_automorphism hr e

theorem reachable_map_iff_fixed {a q k : Nat} {A : Automaton a q k 0}
    (word : List (Letter Rat a)) (st : Configuration Value q k) (e : Rat ≃o Rat)
    (hw : ∀ x ∈ word, e x.2 = x.2) :
    Reachable A word (mapConfiguration (mapValue e) st) ↔ Reachable A word st := by
  have hword : word.map (mapLetter e) = word := by
    apply (list_map_eq_self_iff _ _).mpr
    intro x hx; exact Prod.ext rfl (hw x hx)
  have hinv : word.map (mapLetter e.symm) = word := by
    apply (list_map_eq_self_iff _ _).mpr
    intro x hx
    apply Prod.ext
    · rfl
    · change e.symm x.2 = x.2
      exact (congrArg e.symm (hw x hx)).symm.trans (e.symm_apply_apply x.2)
  constructor
  · intro h
    simpa only [hinv, mapConfiguration_inverse] using reachable_map h e.symm
  · intro h
    simpa only [hword] using reachable_map h e

noncomputable def configVector {a q k : Nat} (A : Automaton a q k 0)
    (word : List (Letter Rat a)) (st : Configuration Value q k) : Rat := by
  classical
  exact if Live A st ∧ Reachable A word st then 1 else 0

theorem configVector_fixed {a q k : Nat} (A : Automaton a q k 0)
    (word : List (Letter Rat a)) (st : Configuration Value q k) (e : Rat ≃o Rat)
    (hw : ∀ x ∈ word, e x.2 = x.2) :
    configVector A word (mapConfiguration (mapValue e) st) = configVector A word st := by
  unfold configVector
  rw [live_map_iff, reachable_map_iff_fixed word st e hw]

theorem configVector_finitely_supported {a q k : Nat} (A : Automaton a q k 0)
    (word : List (Letter Rat a)) :
    ∃ atoms : Finset Rat, ∀ e : Rat ≃o Rat, (∀ x ∈ atoms, e x = x) →
      ∀ st, configVector A word (mapConfiguration (mapValue e) st) = configVector A word st := by
  classical
  refine ⟨(word.map Prod.snd).toFinset, ?_⟩
  intro e he st
  apply configVector_fixed
  intro x hx
  exact he x.2 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))

theorem split_run_append {α : Type} [LT α] {a q k c : Nat}
    {A : Automaton a q k c} {cs : Fin c → α}
    (left right : List (Letter α a)) (start last : Configuration α q k)
    (trace : List (Configuration α q k))
    (hr : Run A cs start (left ++ right) trace last) :
    ∃ middle lt rt, trace = lt ++ rt ∧ Run A cs start left lt middle ∧
      Run A cs middle right rt last := by
  induction left generalizing start trace with
  | nil => exact ⟨start, [], trace, rfl, .nil _, hr⟩
  | cons x left ih =>
    cases hr with
    | cons hs htail =>
      obtain ⟨middle, lt, rt, he, hl, hr⟩ := ih _ _ htail
      exact ⟨middle, _ :: lt, rt, by simp [he], .cons hs hl, hr⟩

theorem reachable_append_iff {a q k : Nat} (A : Automaton a q k 0)
    (word : List (Letter Rat a)) (x : Letter Rat a) (target : Configuration Value q k) :
    Reachable A (word ++ [x]) target ↔
      ∃ p, Reachable A word p ∧ Step A noConstants p (mapLetter some x) target := by
  constructor
  · rintro ⟨trace, hr⟩
    simp only [inputWord, List.map_append] at hr
    obtain ⟨p, lt, rt, _, hl, ht⟩ := split_run_append _ _ _ _ _ hr
    cases ht with
    | cons hs hnil =>
      cases hnil
      exact ⟨p, ⟨lt, hl⟩, hs⟩
  · rintro ⟨p, ⟨trace, hr⟩, hs⟩
    refine ⟨trace ++ [target], ?_⟩
    simpa only [inputWord, List.map_append, List.map_cons, List.map_nil] using
      append_run hr (.cons hs (.nil target))

theorem live_reachable_append_iff {a q k : Nat} (A : Automaton a q k 0)
    (word : List (Letter Rat a)) (x : Letter Rat a) (target : Configuration Value q k) :
    (Live A target ∧ Reachable A (word ++ [x]) target) ↔
      ∃ p, (Live A p ∧ Reachable A word p) ∧
        (Step A noConstants p (mapLetter some x) target ∧ Live A target) := by
  constructor
  · rintro ⟨hl, hr⟩
    obtain ⟨p, hp, hs⟩ := (reachable_append_iff A word x target).mp hr
    exact ⟨p, ⟨live_predecessor x hs hl, hp⟩, hs, hl⟩
  · rintro ⟨p, ⟨_, hp⟩, hs, hl⟩
    exact ⟨hl, (reachable_append_iff A word x target).mpr ⟨p, hp, hs⟩⟩

theorem final_live {a q k : Nat} {A : Automaton a q k 0}
    (st : Configuration Value q k) (hf : A.final st.1 = true) : Live A st :=
  ⟨[], [], st, .nil st, hf⟩

theorem accepts_iff_live_reachable_final {a q k : Nat} (A : Automaton a q k 0)
    (word : List (Letter Rat a)) :
    Accepts A word ↔ ∃ st, (Live A st ∧ Reachable A word st) ∧ A.final st.1 = true := by
  constructor
  · rintro ⟨trace, st, hr, hf⟩
    exact ⟨st, ⟨final_live st hf, ⟨trace, hr⟩⟩, hf⟩
  · rintro ⟨st, ⟨_, trace, hr⟩, hf⟩
    exact ⟨trace, st, hr, hf⟩

theorem reachable_final_unique {a q k : Nat} {A : Automaton a q k 0}
    (hu : Unambiguous A) (word : List (Letter Rat a))
    (p₁ p₂ : Configuration Value q k) (h₁ : Reachable A word p₁) (h₂ : Reachable A word p₂)
    (hf₁ : A.final p₁.1 = true) (hf₂ : A.final p₂.1 = true) : p₁ = p₂ := by
  obtain ⟨t₁, hr₁⟩ := h₁
  obtain ⟨t₂, hr₂⟩ := h₂
  have heq := hu word t₁ t₂ ⟨p₁, hr₁, hf₁⟩ ⟨p₂, hr₂, hf₂⟩
  rw [heq] at hr₁
  exact run_last_unique hr₁ hr₂

end RegisterAutomata.Dense
