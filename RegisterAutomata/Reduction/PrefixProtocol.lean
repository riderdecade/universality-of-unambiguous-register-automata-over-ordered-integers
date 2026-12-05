import RegisterAutomata.Reduction.PrefixCompiler
import Mathlib.Order.Fin.Basic

namespace RegisterAutomata.Prefix

attribute [local instance] Dense.valueLT

def anchorProgress {s c : Nat} (spec : CoreSpec s c) (anchors : Fin s → Rat)
    (j : Nat) (i : Fin s) : Dense.Value :=
  if i.val < j then some (anchors i)
  else if j = 0 then none else some (anchors ⟨0, spec.positive⟩)

def workProgress {s c : Nat} (spec : CoreSpec s c) (anchors : Fin s → Rat)
    (j : Nat) : Dense.Value :=
  if j = 0 then none
  else if j < s then some (anchors ⟨0, spec.positive⟩)
  else some (anchors spec.zeroAnchor)

def prefixRegisters {s k c : Nat} (spec : CoreSpec s c) (anchors : Fin s → Rat)
    (j : Nat) : Fin (s + k) → Dense.Value :=
  joinRegisters (anchorProgress spec anchors j) (fun _ => workProgress spec anchors j)

theorem prefixRegisters_zero {s k c : Nat} (spec : CoreSpec s c)
    (anchors : Fin s → Rat) : prefixRegisters (k := k) spec anchors 0 = fun _ => none := by
  funext r
  unfold prefixRegisters joinRegisters anchorProgress workProgress
  split_ifs <;> simp_all

theorem prefixRegisters_complete {s k c : Nat} (spec : CoreSpec s c)
    (anchors : Fin s → Rat) :
    prefixRegisters (k := k) spec anchors s =
      joinRegisters (fun i => some (anchors i)) (fun _ => some (anchors spec.zeroAnchor)) := by
  have ha : anchorProgress spec anchors s = fun i => some (anchors i) := by
    funext i
    simp [anchorProgress]
  have hw : workProgress spec anchors s = some (anchors spec.zeroAnchor) := by
    simp [workProgress, Nat.ne_of_gt spec.positive]
  simp only [prefixRegisters, ha, hw]

theorem anchorProgress_step {s c : Nat} (spec : CoreSpec s c)
    (anchors : Fin s → Rat) (j i : Fin s) :
    anchorProgress spec anchors (j.val + 1) i =
      if j.val = 0 then some (anchors j)
      else if i.val = j.val then some (anchors j)
      else anchorProgress spec anchors j.val i := by
  by_cases hj : j.val = 0
  · have hz : j = ⟨0, spec.positive⟩ := Fin.ext hj
    subst j
    by_cases hi : i.val = 0
    · have hiz : i = ⟨0, spec.positive⟩ := Fin.ext hi
      subst i
      simp [anchorProgress]
    · have hi' : ¬i.val < 1 := by omega
      simp [anchorProgress, hi']
  · by_cases hij : i.val = j.val
    · have he : i = j := Fin.ext hij
      subst i
      simp [anchorProgress, hj]
    · have he : (i.val < j.val + 1) ↔ i.val < j.val := by omega
      simp [anchorProgress, hj, hij, he]

theorem workProgress_step {s c : Nat} (spec : CoreSpec s c)
    (anchors : Fin s → Rat) (j : Fin s) :
    workProgress spec anchors (j.val + 1) =
      if j.val = 0 then some (anchors j)
      else if j.val + 1 = s then
        if spec.zeroAnchor.val = j.val then some (anchors j)
        else anchorProgress spec anchors j.val spec.zeroAnchor
      else workProgress spec anchors j.val := by
  by_cases hj : j.val = 0
  · have hz : j = ⟨0, spec.positive⟩ := Fin.ext hj
    subst j
    by_cases hs : s = 1
    · have he : spec.zeroAnchor = ⟨0, spec.positive⟩ := by
        apply Fin.ext
        have := spec.zeroAnchor.isLt
        omega
      simp [workProgress, hs, he]
    · have hsgt : 1 < s := by have := spec.positive; omega
      simp [workProgress, hsgt]
  · by_cases hlast : j.val + 1 = s
    · by_cases he : spec.zeroAnchor.val = j.val
      · have hei : spec.zeroAnchor = j := Fin.ext he
        simp [workProgress, hj, hlast, hei, Nat.ne_of_gt spec.positive]
      · have hbefore : spec.zeroAnchor.val < j.val := by
          have := spec.zeroAnchor.isLt
          omega
        simp [workProgress, anchorProgress, hj, hlast, he, hbefore, Nat.ne_of_gt spec.positive]
    · have hnext : j.val + 1 < s := by have := j.isLt; omega
      simp [workProgress, hj, hlast, hnext, j.isLt]

theorem prefixRhs_matches_next {s k c : Nat} (spec : CoreSpec s c)
    (anchors : Fin s → Rat) (j : Fin s) (r : Fin (s + k)) :
    (prefixRhs spec j r).eval Dense.noConstants (some (anchors j))
      (prefixRegisters spec anchors j.val) (prefixRegisters spec anchors (j.val + 1)) =
      prefixRegisters spec anchors (j.val + 1) r := by
  refine Fin.addCases ?_ ?_ r
  · intro i
    change (prefixRhs spec j (anchorIndex i)).eval Dense.noConstants (some (anchors j))
        (prefixRegisters spec anchors j.val) (prefixRegisters spec anchors (j.val + 1)) =
        prefixRegisters spec anchors (j.val + 1) (anchorIndex i)
    rw [show prefixRegisters spec anchors (j.val + 1) (anchorIndex i) =
      anchorProgress spec anchors (j.val + 1) i from joinRegisters_anchor ..]
    rw [anchorProgress_step]
    unfold prefixRhs
    simp only [anchorIndex, i.isLt, ite_true]
    split_ifs <;> simp_all [Term.eval, prefixRegisters, joinRegisters]
  · intro i
    change (prefixRhs spec j (workIndex i)).eval Dense.noConstants (some (anchors j))
        (prefixRegisters spec anchors j.val) (prefixRegisters spec anchors (j.val + 1)) =
        prefixRegisters spec anchors (j.val + 1) (workIndex i)
    rw [show prefixRegisters spec anchors (j.val + 1) (workIndex i) =
      workProgress spec anchors (j.val + 1) from joinRegisters_work ..]
    rw [workProgress_step]
    unfold prefixRhs
    have hnot : ¬(workIndex (s := s) i).val < s := by simp [workIndex]
    simp only [hnot, ite_false]
    split_ifs <;> simp_all [Term.eval, prefixRegisters]

theorem prefixGuard_step {s k c : Nat} (spec : CoreSpec s c)
    (anchors : Fin s → Rat) (hincreasing : StrictMono anchors) (j : Fin s) :
    (prefixGuard (k := k) spec j).eval Dense.noConstants (some (anchors j))
      (prefixRegisters spec anchors j.val) (prefixRegisters spec anchors (j.val + 1)) := by
  constructor
  · by_cases hj : j.val = 0
    · simp [hj, Guard.eval]
    · change (if h : j.val = 0 then Guard.truth else
        Guard.less (.old (anchorIndex ⟨j.val - 1, by omega⟩)) .input).eval
        Dense.noConstants (some (anchors j)) (prefixRegisters spec anchors j.val)
        (prefixRegisters spec anchors (j.val + 1))
      simp only [hj, dite_false, Guard.eval, Term.eval, prefixRegisters, joinRegisters_anchor]
      have hprev : j.val - 1 < j.val := by omega
      simp only [anchorProgress, hprev, ite_true]
      exact hincreasing hprev
  · apply (allGuards_eval_iff ..).mpr
    intro r
    exact (prefixRhs_matches_next spec anchors j r).symm

def freshLetter (a : Nat) : Fin (a + 1) := ⟨a, by omega⟩

def prefixControl {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) (j : Nat) : Fin (s + q) :=
  if hj : j < s then ⟨j, by omega⟩
  else ⟨s + A.initial.val, by have := A.initial.isLt; omega⟩

def prefixState {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) (anchors : Fin s → Rat) (j : Nat) :
    Configuration Dense.Value (s + q) (s + k) :=
  (prefixControl spec A j, prefixRegisters spec anchors j)

theorem compiled_prefix_step {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) (anchors : Fin s → Rat)
    (hincreasing : StrictMono anchors) (j : Fin s) :
    Step (compile spec A) Dense.noConstants (prefixState spec A anchors j.val)
      (freshLetter a, some (anchors j)) (prefixState spec A anchors (j.val + 1)) := by
  have hcontrol : prefixControl spec A (j.val + 1) = prefixTarget spec A j := rfl
  unfold Step prefixState
  simp only [prefixControl, j.isLt, dite_true]
  change ((compile spec A).guard ⟨j.val, by omega⟩ (freshLetter a)
    (prefixControl spec A (j.val + 1))).eval Dense.noConstants (some (anchors j))
    (prefixRegisters spec anchors j.val) (prefixRegisters spec anchors (j.val + 1))
  rw [hcontrol]
  simpa [compile, freshLetter, j.isLt] using prefixGuard_step spec anchors hincreasing j

theorem run_ofFn {α : Type} [LT α] {a q k c : Nat}
    (A : Automaton a q k c) (constants : Fin c → α) (n : Nat)
    (states : Fin (n + 1) → Configuration α q k) (letters : Fin n → Letter α a)
    (hsteps : ∀ i : Fin n, Step A constants (states i.castSucc) (letters i) (states i.succ)) :
    Run A constants (states 0) (List.ofFn letters) (List.ofFn (fun i => states i.succ))
      (states (Fin.last n)) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    apply Run.cons (hsteps 0)
    exact ih (fun i => states i.succ) (fun i => letters i.succ) (fun i => hsteps i.succ)

def prefixWord {a s c : Nat} (_spec : CoreSpec s c) (anchors : Fin s → Rat) :
    List (Letter Rat (a + 1)) :=
  List.ofFn (fun i => (freshLetter a, anchors i))

/-- Every strictly increasing anchor prefix has an actual complete run from the
compiled bottom initialization to the correctly initialized simulation state. -/
theorem prefix_run {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) (anchors : Fin s → Rat) (hincreasing : StrictMono anchors) :
    ∃ trace, Run (compile spec A) Dense.noConstants
      ((compile spec A).initial, fun _ => none)
      (Dense.inputWord (prefixWord (a := a) spec anchors)) trace
      (⟨s + A.initial.val, by have := A.initial.isLt; omega⟩,
        joinRegisters (fun i => some (anchors i)) (fun _ => some (anchors spec.zeroAnchor))) := by
  let states := fun j : Fin (s + 1) => prefixState spec A anchors j.val
  let letters := fun i : Fin s => (freshLetter a, some (anchors i))
  have hr := run_ofFn (compile spec A) Dense.noConstants s states letters
    (fun i => compiled_prefix_step spec A anchors hincreasing i)
  refine ⟨List.ofFn (fun i : Fin s => states i.succ), ?_⟩
  have hz : prefixControl spec A 0 = (compile spec A).initial := by
    simp [prefixControl, compile, spec.positive]
  have hs : prefixControl spec A s = ⟨s + A.initial.val, by have := A.initial.isLt; omega⟩ := by
    simp [prefixControl]
  simpa only [states, letters, prefixState, Fin.val_zero, hz, prefixRegisters_zero,
    Fin.val_last, hs, prefixRegisters_complete, Dense.inputWord, prefixWord,
    List.map_ofFn, Function.comp_def, mapLetter] using hr

theorem compiled_prefix_step_unique {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) (anchors : Fin s → Rat)
    (hincreasing : StrictMono anchors) (j : Fin s)
    (target : Configuration Dense.Value (s + q) (s + k))
    (hstep : Step (compile spec A) Dense.noConstants (prefixState spec A anchors j.val)
      (freshLetter a, some (anchors j)) target) :
    target = prefixState spec A anchors (j.val + 1) := by
  have hg : (if target.1 = prefixTarget spec A j then prefixGuard spec j else falseGuard).eval
      Dense.noConstants (some (anchors j)) (prefixRegisters spec anchors j.val) target.2 := by
    simpa [Step, prefixState, prefixControl, compile, freshLetter, j.isLt] using hstep
  have ht : target.1 = prefixTarget spec A j := by
    by_contra h
    simpa [h, falseGuard, Guard.eval] using hg
  have hguard : (prefixGuard spec j).eval Dense.noConstants (some (anchors j))
      (prefixRegisters spec anchors j.val) target.2 := by simpa [ht] using hg
  have hv := prefixGuard_unique_update spec j (some (anchors j))
    (prefixRegisters spec anchors j.val) target.2 (prefixRegisters spec anchors (j.val + 1))
    hguard (prefixGuard_step spec anchors hincreasing j)
  apply Prod.ext
  · exact ht
  · exact hv

theorem run_ofFn_unique {α : Type} [LT α] {a q k c : Nat}
    (A : Automaton a q k c) (constants : Fin c → α) (n : Nat)
    (states : Fin (n + 1) → Configuration α q k) (letters : Fin n → Letter α a)
    (hsteps : ∀ i : Fin n, ∀ t, Step A constants (states i.castSucc) (letters i) t →
      t = states i.succ)
    (trace : List (Configuration α q k)) (last : Configuration α q k)
    (hr : Run A constants (states 0) (List.ofFn letters) trace last) :
    trace = List.ofFn (fun i => states i.succ) ∧ last = states (Fin.last n) := by
  induction n generalizing trace last with
  | zero =>
    simp only [List.ofFn_zero] at hr
    cases hr
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [List.ofFn_succ] at hr
    cases hr with
    | cons hs htail =>
      have ht := hsteps 0 _ hs
      subst ht
      obtain ⟨htrace, hlast⟩ := ih (fun i => states i.succ) (fun i => letters i.succ)
        (fun i => hsteps i.succ) _ _ htail
      constructor
      · simpa [List.ofFn_succ] using congrArg (List.cons (states (Fin.succ 0))) htrace
      · exact hlast

theorem prefix_run_unique {a q k c s : Nat} (spec : CoreSpec s c)
    (A : Automaton a q k c) (anchors : Fin s → Rat) (hincreasing : StrictMono anchors)
    (trace : List (Configuration Dense.Value (s + q) (s + k)))
    (last : Configuration Dense.Value (s + q) (s + k))
    (hr : Run (compile spec A) Dense.noConstants
      ((compile spec A).initial, fun _ => none)
      (Dense.inputWord (prefixWord (a := a) spec anchors)) trace last) :
    trace = List.ofFn (fun i : Fin s => prefixState spec A anchors (i.val + 1)) ∧
      last = prefixState spec A anchors s := by
  have hz : prefixState spec A anchors 0 = ((compile spec A).initial, fun _ => none) := by
    simp [prefixState, prefixControl, compile, spec.positive, prefixRegisters_zero]
  have hr' : Run (compile spec A) Dense.noConstants (prefixState spec A anchors 0)
      (List.ofFn (fun i : Fin s => (freshLetter a, some (anchors i)))) trace last := by
    simpa [hz, Dense.inputWord, prefixWord, List.map_ofFn, Function.comp_def, mapLetter] using hr
  exact run_ofFn_unique (compile spec A) Dense.noConstants s
    (fun j => prefixState spec A anchors j.val)
    (fun i => (freshLetter a, some (anchors i)))
    (fun i => compiled_prefix_step_unique spec A anchors hincreasing i) trace last hr'

end RegisterAutomata.Prefix
