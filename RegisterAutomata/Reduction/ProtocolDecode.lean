import RegisterAutomata.Reduction.CompiledLanguage
import Mathlib.Data.List.OfFn

namespace RegisterAutomata.Prefix

attribute [local instance] Dense.valueLT

theorem prefix_step_iff {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) (j : Fin s) (old : Fin (s + k) → Dense.Value)
    (x : Letter Dense.Value (a + 1)) (target : Configuration Dense.Value (s + q) (s + k)) :
    Step (compile spec A) Dense.noConstants (⟨j.val, by omega⟩, old) x target ↔
      x.1 = freshLetter a ∧ target.1 = prefixTarget spec A j ∧
        (prefixGuard spec j).eval Dense.noConstants x.2 old target.2 := by
  have hx : x.1.val = a ↔ x.1 = freshLetter a := by
    constructor
    · intro h; apply Fin.ext; exact h
    · intro h; exact congrArg Fin.val h
  simp only [Step, compile, j.isLt, dite_true]
  split_ifs with h
  · simp only [hx] at h
    exact ⟨fun hg => ⟨h.1, h.2, hg⟩, fun hg => hg.2.2⟩
  · constructor
    · intro hg; exact False.elim (hg True.intro)
    · rintro ⟨hl, ht, _⟩
      exact False.elim (h ⟨hx.mpr hl, ht⟩)

theorem prefix_too_short {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) (word : List (Letter Dense.Value (a + 1)))
    (j : Fin s) (old : Fin (s + k) → Dense.Value)
    (trace : List (Configuration Dense.Value (s + q) (s + k)))
    (last : Configuration Dense.Value (s + q) (s + k))
    (hshort : j.val + word.length < s)
    (hr : Run (compile spec A) Dense.noConstants (⟨j.val, by omega⟩, old) word trace last) :
    (compile spec A).final last.1 = false := by
  induction word generalizing j old trace with
  | nil =>
    cases hr
    simp [compile, j.isLt]
  | cons x word ih =>
    cases hr with
    | @cons _ target _ _ _ tailTrace hs htail =>
      have ht := ((prefix_step_iff spec A j old x target).mp hs).2.1
      have hj : j.val + 1 < s := by simp only [List.length_cons] at hshort; omega
      have hc : target.1 = ⟨j.val + 1, by omega⟩ := by simpa [prefixTarget, hj] using ht
      have htail' : Run (compile spec A) Dense.noConstants
          (⟨j.val + 1, by omega⟩, target.2) word tailTrace last := by simpa [← hc] using htail
      exact ih ⟨j.val + 1, hj⟩ target.2 _ (by change j.val + 1 + word.length < s; simp only [List.length_cons] at hshort; omega) htail'

theorem accepted_length_at_least_core {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) (word : List (Letter Rat (a + 1)))
    (trace : List (Configuration Dense.Value (s + q) (s + k)))
    (hr : Dense.AcceptingTrace (compile spec A) word trace) : s ≤ word.length := by
  by_contra h
  obtain ⟨last, hrun, hf⟩ := hr
  have hh := prefix_too_short spec A (Dense.inputWord word) ⟨0, spec.positive⟩
    (fun _ => none) trace last (by simp [Dense.inputWord]; omega) hrun
  rw [hh] at hf
  cases hf

theorem prefix_step_canonical {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) (anchors : Fin s → Rat) (j : Fin s)
    (letter : Fin (a + 1)) (target : Configuration Dense.Value (s + q) (s + k))
    (hstep : Step (compile spec A) Dense.noConstants (prefixState spec A anchors j.val)
      (letter, some (anchors j)) target) :
    letter = freshLetter a ∧ target = prefixState spec A anchors (j.val + 1) ∧
      (∀ hj : j.val ≠ 0, anchors ⟨j.val - 1, by omega⟩ < anchors j) := by
  have hs : Step (compile spec A) Dense.noConstants
      (⟨j.val, by omega⟩, prefixRegisters spec anchors j.val) (letter, some (anchors j)) target := by
    simpa [prefixState, prefixControl, j.isLt] using hstep
  obtain ⟨hl, ht, hg⟩ := (prefix_step_iff spec A j _ _ target).mp hs
  refine ⟨hl, ?_, ?_⟩
  · apply Prod.ext
    · exact ht
    · funext r
      have he := (allGuards_eval_iff ..).mp hg.2 r
      exact he.trans ((prefixRhs_eval_independent spec j r (some (anchors j))
        (prefixRegisters spec anchors j.val) target.2 (prefixRegisters spec anchors (j.val + 1))).trans
        (prefixRhs_matches_next spec anchors j r))
  · intro hj
    have hh := hg.1
    change (if h : j.val = 0 then Guard.truth else
      Guard.less (.old (anchorIndex ⟨j.val - 1, by omega⟩)) .input).eval
      Dense.noConstants (some (anchors j)) (prefixRegisters spec anchors j.val) target.2 at hh
    have hp : j.val - 1 < j.val := by omega
    simpa [hj, Guard.eval, Term.eval, prefixRegisters, anchorProgress, hp, some_lt_some] using hh

theorem run_ofFn_steps {α : Type} [LT α] {a q k c : Nat}
    (A : Automaton a q k c) (cs : Fin c → α) (n : Nat)
    (states : Fin (n + 1) → Configuration α q k) (letters : Fin n → Letter α a)
    (hr : Run A cs (states 0) (List.ofFn letters)
      (List.ofFn (fun i => states i.succ)) (states (Fin.last n))) :
    ∀ i : Fin n, Step A cs (states i.castSucc) (letters i) (states i.succ) := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [List.ofFn_succ] at hr
    cases hr with
    | cons hs htail =>
      intro i
      induction i using Fin.cases with
      | zero => exact hs
      | succ i => exact ih (fun j => states j.succ) (fun j => letters j.succ) htail i

theorem prefix_ofFn_decode {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) (letters : Fin s → Letter Rat (a + 1))
    (trace : List (Configuration Dense.Value (s + q) (s + k)))
    (last : Configuration Dense.Value (s + q) (s + k))
    (hr : Run (compile spec A) Dense.noConstants ((compile spec A).initial, fun _ => none)
      (List.ofFn (fun i => mapLetter some (letters i))) trace last) :
    (∀ i, (letters i).1 = freshLetter a) ∧ StrictMono (fun i => (letters i).2) ∧
      trace = canonicalPrefixTrace spec A (fun i => (letters i).2) ∧
      last = prefixState spec A (fun i => (letters i).2) s := by
  let anchors := fun i => (letters i).2
  let states := fun j : Fin (s + 1) => prefixState spec A anchors j.val
  let inputs := fun i => mapLetter some (letters i)
  have hz : states 0 = ((compile spec A).initial, fun _ => none) := by
    simp [states, prefixState, prefixControl, compile, spec.positive, prefixRegisters_zero]
  have hr' : Run (compile spec A) Dense.noConstants (states 0) (List.ofFn inputs) trace last := by
    simpa only [hz] using hr
  have huniq := run_ofFn_unique (compile spec A) Dense.noConstants s states inputs
    (fun i target hs => (prefix_step_canonical spec A anchors i (letters i).1 target hs).2.1)
    trace last hr'
  have hcanon : Run (compile spec A) Dense.noConstants (states 0) (List.ofFn inputs)
      (List.ofFn (fun i => states i.succ)) (states (Fin.last s)) := by
    simpa only [huniq.1, huniq.2] using hr'
  have hsteps := run_ofFn_steps (compile spec A) Dense.noConstants s states inputs hcanon
  have hinfo := fun i : Fin s => prefix_step_canonical spec A anchors i (letters i).1 _ (hsteps i)
  refine ⟨fun i => (hinfo i).1, ?_, huniq.1, huniq.2⟩
  cases s with
  | zero => exact False.elim (Nat.not_lt_zero _ spec.positive)
  | succ n =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hh := (hinfo i.succ).2.2 (by simp)
    have he : (⟨i.succ.val - 1, by omega⟩ : Fin (n + 1)) = i.castSucc := by
      apply Fin.ext
      simp
    rw [he] at hh
    exact hh

theorem simulation_suffix_letters {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) (anchors : Fin s → Rat)
    (old : Configuration Rat q k) (word : List (Letter Rat (a + 1)))
    (trace : List (Configuration Dense.Value (s + q) (s + k)))
    (last : Configuration Dense.Value (s + q) (s + k))
    (hr : Run (compile spec A) Dense.noConstants (simulationState anchors old)
      (Dense.inputWord word) trace last) :
    ∃ originalWord : List (Letter Rat a), word = originalWord.map (fun x => (x.1.castSucc, x.2)) := by
  induction word generalizing old trace with
  | nil => exact ⟨[], rfl⟩
  | cons x word ih =>
    cases hr with
    | cons hs htail =>
      have hp : ¬s + old.1.val < s := by omega
      have hx : x.1.val < a := by
        by_contra h
        simpa [Step, compile, simulationState, mapLetter, hp, h, falseGuard, Guard.eval] using hs
      let y : Letter Rat a := (⟨x.1.val, hx⟩, x.2)
      have hy : simulationLetter y = mapLetter some x := rfl
      rw [← hy] at hs
      obtain ⟨next, heq, _⟩ := simulation_step_decode spec A anchors old y _ hs
      subst heq
      obtain ⟨originalWord, hword⟩ := ih next _ htail
      exact ⟨y :: originalWord, by simp [hword, y]⟩

theorem accepted_word_encoding {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) (word : List (Letter Rat (a + 1)))
    (trace : List (Configuration Dense.Value (s + q) (s + k)))
    (hr : Dense.AcceptingTrace (compile spec A) word trace) :
    ∃ anchors : Fin s → Rat, StrictMono anchors ∧
      ∃ originalWord : List (Letter Rat a), word = encodedWord spec anchors originalWord := by
  have hlen := accepted_length_at_least_core spec A word trace hr
  let left := word.take s
  let right := word.drop s
  have hleftlen : left.length = s := by simp [left, Nat.min_eq_left hlen]
  let letters : Fin s → Letter Rat (a + 1) := fun i => left.get (Fin.cast hleftlen.symm i)
  have hletters : List.ofFn letters = left := by
    exact (List.ofFn_congr hleftlen left.get).symm.trans (List.ofFn_get left)
  obtain ⟨last, hrun, _⟩ := hr
  have hsplit : Dense.inputWord word = Dense.inputWord left ++ Dense.inputWord right := by
    simp only [Dense.inputWord, ← List.map_append, left, right, List.take_append_drop]
  rw [hsplit] at hrun
  obtain ⟨middle, lt, rt, _, hprefix, hsuffix⟩ := run_splitAppend _ _ _ _ _ hrun
  have hp : Run (compile spec A) Dense.noConstants ((compile spec A).initial, fun _ => none)
      (List.ofFn (fun i => mapLetter some (letters i))) lt middle := by
    simpa only [Dense.inputWord, ← hletters, List.map_ofFn, Function.comp_def] using hprefix
  obtain ⟨hletter, hinc, _, hmiddle⟩ := prefix_ofFn_decode spec A letters lt middle hp
  rw [hmiddle, prefix_end] at hsuffix
  obtain ⟨originalWord, hright⟩ := simulation_suffix_letters spec A (fun i => (letters i).2)
    _ right rt last hsuffix
  refine ⟨fun i => (letters i).2, hinc, originalWord, ?_⟩
  have hleft : left = prefixWord (a := a) spec (fun i => (letters i).2) := by
    rw [← hletters]
    apply congrArg List.ofFn
    funext i
    exact Prod.ext (hletter i) rfl
  calc
    word = left ++ right := (List.take_append_drop s word).symm
    _ = encodedWord spec (fun i => (letters i).2) originalWord := by rw [hleft, hright]; rfl

end RegisterAutomata.Prefix
