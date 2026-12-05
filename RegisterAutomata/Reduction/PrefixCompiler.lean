import RegisterAutomata.Dense.DenseModel

namespace RegisterAutomata.Prefix

attribute [local instance] Dense.valueLT

/-- Finite combinatorial core specification. The later integer-instance adapter
must compute these indices from the full interval of named integer constants. -/
structure CoreSpec (s c : Nat) where
  positive : 0 < s
  zeroAnchor : Fin s
  constantAnchor : Fin c → Fin s

def anchorIndex {s k : Nat} (i : Fin s) : Fin (s + k) :=
  ⟨i.val, by omega⟩

def workIndex {s k : Nat} (i : Fin k) : Fin (s + k) :=
  ⟨s + i.val, by omega⟩

def falseGuard {k c : Nat} : Guard k c := .neg .truth

def orGuard {k c : Nat} (g h : Guard k c) : Guard k c :=
  .neg (.conj (.neg g) (.neg h))

def allGuards {n k c : Nat} (f : Fin n → Guard k c) : Guard k c :=
  (List.ofFn f).foldr Guard.conj .truth

def anyGuards {n k c : Nat} (f : Fin n → Guard k c) : Guard k c :=
  (List.ofFn f).foldr orGuard falseGuard

def translateTerm {s k c : Nat} (spec : CoreSpec s c) : Term k c → Term (s + k) 0
  | .input => .input
  | .old i => .old (workIndex i)
  | .new i => .new (workIndex i)
  | .constant i => .old (anchorIndex (spec.constantAnchor i))

def translateGuard {s k c : Nat} (spec : CoreSpec s c) : Guard k c → Guard (s + k) 0
  | .truth => .truth
  | .equal x y => .equal (translateTerm spec x) (translateTerm spec y)
  | .less x y => .less (translateTerm spec x) (translateTerm spec y)
  | .neg g => .neg (translateGuard spec g)
  | .conj g h => .conj (translateGuard spec g) (translateGuard spec h)

/-- Only old anchor values occur here; simulation freezes all anchor slots. -/
def domainGuard {s k c : Nat} (spec : CoreSpec s c) (t : Term (s + k) 0) :
    Guard (s + k) 0 :=
  orGuard (.less t (.old (anchorIndex ⟨0, spec.positive⟩)))
    (orGuard (.less (.old (anchorIndex ⟨s - 1, by have := spec.positive; omega⟩)) t)
      (anyGuards (fun i : Fin s => .equal t (.old (anchorIndex i)))))

def freezeAnchors {s k : Nat} : Guard (s + k) 0 :=
  allGuards (fun i : Fin s => .equal (.new (anchorIndex i)) (.old (anchorIndex i)))

/-- Right hand sides use only input/old registers, so every prefix update is
uniquely prescribed, including all slots not yet carrying their final anchor. -/
def prefixRhs {s k c : Nat} (spec : CoreSpec s c) (j : Fin s) (r : Fin (s + k)) :
    Term (s + k) 0 :=
  if j.val = 0 then .input
  else if r.val < s then
    if r.val = j.val then .input else .old r
  else if j.val + 1 = s then
    if spec.zeroAnchor.val = j.val then .input else .old (anchorIndex spec.zeroAnchor)
  else .old r

def prefixGuard {s k c : Nat} (spec : CoreSpec s c) (j : Fin s) : Guard (s + k) 0 :=
  .conj
    (if hj : j.val = 0 then .truth
     else .less (.old (anchorIndex ⟨j.val - 1, by omega⟩)) .input)
    (allGuards (fun r => .equal (.new r) (prefixRhs spec j r)))

def prefixTarget {a q k c s : Nat} (_spec : CoreSpec s c)
    (A : Automaton a q k c) (j : Fin s) : Fin (s + q) :=
  if hj : j.val + 1 < s then ⟨j.val + 1, by omega⟩
  else ⟨s + A.initial.val, by have := A.initial.isLt; omega⟩

/-- Actual finite constant-free GURA syntax. Fresh letter is index a. Prefix
states are 0,...,s-1; simulation states are s,...,s+q-1. This definition has no
correctness theorem for its complete runs yet. -/
def compile {a q k c s : Nat} (spec : CoreSpec s c) (A : Automaton a q k c) :
    Automaton (a + 1) (s + q) (s + k) 0 where
  initial := ⟨0, by have := spec.positive; omega⟩
  final p := if hp : p.val < s then false else A.final ⟨p.val - s, by omega⟩
  guard p letter target :=
    if hp : p.val < s then
      if letter.val = a ∧ target = prefixTarget spec A ⟨p.val, hp⟩ then
        prefixGuard spec ⟨p.val, hp⟩
      else falseGuard
    else if hl : letter.val < a then
      if ht : s ≤ target.val then
        .conj freezeAnchors
          (.conj (domainGuard spec .input)
            (.conj (allGuards (fun i : Fin k => domainGuard spec (.new (workIndex i))))
              (translateGuard spec (A.guard ⟨p.val - s, by omega⟩ ⟨letter.val, hl⟩
                ⟨target.val - s, by omega⟩))))
      else falseGuard
    else falseGuard

/-- The comparison language is valid-prefix plus arbitrary domain-valid suffix,
not the entire rational input universe. Determinism/language characterization
still require the forthcoming protocol proof. -/
def checker {a s c : Nat} (spec : CoreSpec s c) : Automaton (a + 1) (s + 1) s 0 :=
  let trivial : Automaton a 1 0 c := {
    initial := ⟨0, by omega⟩
    final := fun _ => true
    guard := fun _ _ _ => .truth }
  compile spec trivial

def joinRegisters {α : Type} {s k : Nat} (anchors : Fin s → α) (work : Fin k → α)
    (r : Fin (s + k)) : α :=
  if hr : r.val < s then anchors ⟨r.val, hr⟩ else work ⟨r.val - s, by omega⟩

@[simp] theorem joinRegisters_anchor {α : Type} {s k : Nat}
    (anchors : Fin s → α) (work : Fin k → α) (i : Fin s) :
    joinRegisters anchors work (anchorIndex i) = anchors i := by
  simp [joinRegisters, anchorIndex]

@[simp] theorem joinRegisters_work {α : Type} {s k : Nat}
    (anchors : Fin s → α) (work : Fin k → α) (i : Fin k) :
    joinRegisters anchors work (workIndex i) = work i := by
  simp [joinRegisters, workIndex]

theorem translateTerm_eval {α : Type} {s k c : Nat} (spec : CoreSpec s c)
    (anchors : Fin s → α) (input : α) (old new : Fin k → α) (t : Term k c) :
    (translateTerm spec t).eval Fin.elim0 input (joinRegisters anchors old)
      (joinRegisters anchors new) = t.eval (anchors ∘ spec.constantAnchor) input old new := by
  cases t <;> simp [translateTerm, Term.eval]

theorem translateGuard_eval_iff {α : Type} [LT α] {s k c : Nat} (spec : CoreSpec s c)
    (anchors : Fin s → α) (input : α) (old new : Fin k → α) (g : Guard k c) :
    (translateGuard spec g).eval Fin.elim0 input (joinRegisters anchors old)
      (joinRegisters anchors new) ↔ g.eval (anchors ∘ spec.constantAnchor) input old new := by
  induction g with
  | truth => rfl
  | equal x y => simp only [translateGuard, Guard.eval, translateTerm_eval]
  | less x y => simp only [translateGuard, Guard.eval, translateTerm_eval]
  | neg g ih => exact not_congr ih
  | conj g h ihg ihh => exact and_congr ihg ihh

theorem allGuards_eval_iff {α : Type} [LT α] {n k c : Nat}
    (constants : Fin c → α) (input : α) (old new : Fin k → α)
    (f : Fin n → Guard k c) :
    (allGuards f).eval constants input old new ↔
      ∀ i, (f i).eval constants input old new := by
  have hlist (gs : List (Guard k c)) :
      (gs.foldr Guard.conj .truth).eval constants input old new ↔
        ∀ g ∈ gs, g.eval constants input old new := by
    induction gs with
    | nil => simp [Guard.eval]
    | cons g gs ih => simp [List.foldr, Guard.eval, ih]
  simpa [allGuards] using hlist (List.ofFn f)

theorem orGuard_eval_iff {α : Type} [LT α] {k c : Nat}
    (constants : Fin c → α) (input : α) (old new : Fin k → α)
    (g h : Guard k c) :
    (orGuard g h).eval constants input old new ↔
      g.eval constants input old new ∨ h.eval constants input old new := by
  classical
  simp only [orGuard, Guard.eval, not_and_or, not_not]

theorem anyGuards_eval_iff {α : Type} [LT α] {n k c : Nat}
    (constants : Fin c → α) (input : α) (old new : Fin k → α)
    (f : Fin n → Guard k c) :
    (anyGuards f).eval constants input old new ↔
      ∃ i, (f i).eval constants input old new := by
  have hlist (gs : List (Guard k c)) :
      (gs.foldr orGuard falseGuard).eval constants input old new ↔
        ∃ g ∈ gs, g.eval constants input old new := by
    induction gs with
    | nil => simp [falseGuard, Guard.eval]
    | cons g gs ih => simp [List.foldr, orGuard_eval_iff, ih]
  simpa [anyGuards] using hlist (List.ofFn f)

theorem domainGuard_eval_iff {α : Type} [LT α] {s k c : Nat}
    (spec : CoreSpec s c) (input : α) (old new : Fin (s + k) → α)
    (t : Term (s + k) 0) :
    (domainGuard spec t).eval Fin.elim0 input old new ↔
      t.eval Fin.elim0 input old new < old (anchorIndex ⟨0, spec.positive⟩) ∨
      old (anchorIndex ⟨s - 1, by have := spec.positive; omega⟩) <
        t.eval Fin.elim0 input old new ∨
      ∃ i : Fin s, t.eval Fin.elim0 input old new = old (anchorIndex i) := by
  simp only [domainGuard, orGuard_eval_iff, anyGuards_eval_iff, Guard.eval, Term.eval]

/-- An actual semantic check against the nonstandard bottom relation: the
finite-core guard cannot admit bottom once its anchor slots hold rational atoms. -/
theorem domainGuard_rejects_bottom {s k c : Nat} (spec : CoreSpec s c)
    (input : Dense.Value) (old new : Fin (s + k) → Dense.Value)
    (hatoms : ∀ i : Fin s, ∃ x : Rat, old (anchorIndex i) = some x)
    (t : Term (s + k) 0) (hbottom : t.eval Fin.elim0 input old new = none) :
    ¬(domainGuard spec t).eval Fin.elim0 input old new := by
  intro h
  rw [domainGuard_eval_iff, hbottom] at h
  rcases h with h | h | ⟨i, hi⟩
  · exact Dense.not_none_lt _ h
  · exact Dense.not_lt_none _ h
  · obtain ⟨x, hx⟩ := hatoms i
    rw [hx] at hi
    cases hi

theorem prefixRhs_eval_independent {α : Type} {s k c : Nat} (spec : CoreSpec s c)
    (j : Fin s) (r : Fin (s + k)) (input : α) (old new₁ new₂ : Fin (s + k) → α) :
    (prefixRhs spec j r).eval Fin.elim0 input old new₁ =
      (prefixRhs spec j r).eval Fin.elim0 input old new₂ := by
  unfold prefixRhs
  split_ifs <;> rfl

theorem prefixGuard_unique_update {α : Type} [LT α] {s k c : Nat}
    (spec : CoreSpec s c) (j : Fin s) (input : α) (old new₁ new₂ : Fin (s + k) → α)
    (h₁ : (prefixGuard spec j).eval Fin.elim0 input old new₁)
    (h₂ : (prefixGuard spec j).eval Fin.elim0 input old new₂) : new₁ = new₂ := by
  have h₁' := (allGuards_eval_iff Fin.elim0 input old new₁ _).mp h₁.2
  have h₂' := (allGuards_eval_iff Fin.elim0 input old new₂ _).mp h₂.2
  funext r
  exact (h₁' r).trans ((prefixRhs_eval_independent spec j r input old new₁ new₂).trans
    (h₂' r).symm)

end RegisterAutomata.Prefix
