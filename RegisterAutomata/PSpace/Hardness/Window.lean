import RegisterAutomata.PSpace.Machine.Prog

namespace RegisterAutomata.PSpace.Hard.Window

open Turing
open Turing.TM2

variable {K : Type} [Fintype K] [DecidableEq K]
variable {Γ : K → Type} {Λ σ : Type}

def depth : Stmt Γ Λ σ → ℕ
  | .push _ _ q => depth q
  | .peek _ _ q => depth q + 1
  | .pop _ _ q => depth q + 1
  | .load _ q => depth q
  | .branch _ q₁ q₂ => max (depth q₁) (depth q₂)
  | .goto _ => 0
  | .halt => 0

structure Effect (Γ : K → Type) where
  pushed : ∀ k, List (Γ k)
  pops : K → ℕ

def Effect.empty : Effect Γ where
  pushed _ := []
  pops _ := 0

def Effect.apply (e : Effect Γ) (s : ∀ k, List (Γ k)) : ∀ k, List (Γ k) :=
  fun k => e.pushed k ++ (s k).drop (e.pops k)

def Effect.push (e : Effect Γ) (k : K) (a : Γ k) : Effect Γ where
  pushed := Function.update e.pushed k (a :: e.pushed k)
  pops := e.pops

def Effect.pop (e : Effect Γ) (k : K) : Effect Γ :=
  if h : e.pushed k = [] then
    { pushed := e.pushed
      pops := Function.update e.pops k (e.pops k + 1) }
  else
    { pushed := Function.update e.pushed k (e.pushed k).tail
      pops := e.pops }

@[simp] theorem Effect.empty_apply (s : ∀ k, List (Γ k)) :
    Effect.empty.apply s = s := by
  funext k
  simp [Effect.empty, Effect.apply]

theorem Effect.apply_push (e : Effect Γ) (s : ∀ k, List (Γ k))
    (k : K) (a : Γ k) :
    (e.push k a).apply s = Function.update (e.apply s) k (a :: e.apply s k) := by
  funext j
  by_cases h : j = k
  · subst j
    simp [Effect.push, Effect.apply]
  · simp [Effect.push, Effect.apply, Function.update, h]

theorem tail_drop {α : Type} (xs : List α) (n : ℕ) :
    (xs.drop n).tail = xs.drop (n + 1) := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih =>
      cases xs with
      | nil => simp
      | cons a xs => simpa [Nat.succ_eq_add_one, Nat.add_assoc] using ih xs

theorem Effect.apply_pop (e : Effect Γ) (s : ∀ k, List (Γ k)) (k : K) :
    (e.pop k).apply s = Function.update (e.apply s) k (e.apply s k).tail := by
  funext j
  by_cases hj : j = k
  · subst j
    by_cases hnil : e.pushed k = []
    · simp [Effect.pop, hnil, Effect.apply, tail_drop]
    · obtain ⟨a, as, ha⟩ := List.exists_cons_of_ne_nil hnil
      simp [Effect.pop, hnil, Effect.apply, ha]
  · by_cases hnil : e.pushed k = [] <;>
      simp [Effect.pop, hnil, Effect.apply, Function.update, hj]

structure Summary (Γ : K → Type) (Λ σ : Type) where
  label : Option Λ
  var : σ
  effect : Effect Γ

def scan (s : ∀ k, List (Γ k)) :
    Stmt Γ Λ σ → σ → Effect Γ → Summary Γ Λ σ
  | .push k f q, v, e => scan s q v (e.push k (f v))
  | .peek k f q, v, e => scan s q (f v (e.apply s k).head?) e
  | .pop k f q, v, e => scan s q (f v (e.apply s k).head?) (e.pop k)
  | .load f q, v, e => scan s q (f v) e
  | .branch f q₁ q₂, v, e => if f v then scan s q₁ v e else scan s q₂ v e
  | .goto f, v, e => ⟨some (f v), v, e⟩
  | .halt, v, e => ⟨none, v, e⟩

def summarize (q : Stmt Γ Λ σ) (v : σ) (s : ∀ k, List (Γ k)) :
    Summary Γ Λ σ := scan s q v Effect.empty

theorem scan_correct (s : ∀ k, List (Γ k)) (q : Stmt Γ Λ σ)
    (v : σ) (e : Effect Γ) :
    let r := scan s q v e
    stepAux q v (e.apply s) = ⟨r.label, r.var, r.effect.apply s⟩ := by
  induction q generalizing v e with
  | push k f q ih =>
      simp only [scan, stepAux]
      rw [← Effect.apply_push]
      exact ih v (e.push k (f v))
  | peek k f q ih =>
      simp only [scan, stepAux]
      exact ih (f v (e.apply s k).head?) e
  | pop k f q ih =>
      simp only [scan, stepAux]
      rw [← Effect.apply_pop]
      exact ih (f v (e.apply s k).head?) (e.pop k)
  | load f q ih =>
      simp only [scan, stepAux]
      exact ih (f v) e
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [scan, stepAux]
      by_cases h : f v <;> simp [h, ih₁, ih₂]
  | goto f => rfl
  | halt => rfl

theorem summarize_correct (q : Stmt Γ Λ σ) (v : σ)
    (s : ∀ k, List (Γ k)) :
    let r := summarize q v s
    stepAux q v s = ⟨r.label, r.var,
      fun k => r.effect.pushed k ++ (s k).drop (r.effect.pops k)⟩ := by
  dsimp only [summarize]
  have h := scan_correct s q v Effect.empty
  rw [Effect.empty_apply] at h
  exact h.trans (by rfl)

theorem head_drop_of_take_eq {α : Type} {xs ys : List α} {p d : ℕ}
    (hpd : p < d) (h : xs.take d = ys.take d) :
    (xs.drop p).head? = (ys.drop p).head? := by
  induction p generalizing xs ys d with
  | zero =>
      cases d with
      | zero => omega
      | succ d =>
          cases xs <;> cases ys <;> simp_all
  | succ p ih =>
      cases d with
      | zero => omega
      | succ d =>
          cases xs with
          | nil =>
              cases ys <;> simp_all
          | cons x xs =>
              cases ys with
              | nil => simp_all
              | cons y ys =>
                  simp only [List.take_succ_cons, List.cons.injEq] at h
                  simp only [List.drop_succ_cons]
                  exact ih (by omega) h.2

theorem Effect.head_eq_of_take_eq (e : Effect Γ) (s t : ∀ k, List (Γ k))
    (D : ℕ) (hw : ∀ k, (s k).take D = (t k).take D) (k : K)
    (hp : e.pops k < D) :
    (e.apply s k).head? = (e.apply t k).head? := by
  by_cases hpush : e.pushed k = []
  · simp [Effect.apply, hpush, head_drop_of_take_eq hp (hw k)]
  · obtain ⟨a, as, ha⟩ := List.exists_cons_of_ne_nil hpush
    simp [Effect.apply, ha]

theorem scan_congr_window (s t : ∀ k, List (Γ k)) (D : ℕ)
    (hw : ∀ k, (s k).take D = (t k).take D)
    (q : Stmt Γ Λ σ) (v : σ) (e : Effect Γ)
    (bound : ∀ k, e.pops k + depth q ≤ D) :
    scan s q v e = scan t q v e := by
  induction q generalizing v e with
  | push k f q ih =>
      simp only [scan]
      apply ih v (e.push k (f v))
      intro j
      by_cases hj : j = k <;> subst_vars <;>
        simp [Effect.push, depth] at bound ⊢ <;> exact bound _
  | peek k f q ih =>
      simp only [scan]
      have hp : e.pops k < D := by
        have := bound k
        simp [depth] at this
        omega
      rw [Effect.head_eq_of_take_eq e s t D hw k hp]
      apply ih
      intro j
      have := bound j
      simp [depth] at this ⊢
      omega
  | pop k f q ih =>
      simp only [scan]
      have hp : e.pops k < D := by
        have := bound k
        simp [depth] at this
        omega
      rw [Effect.head_eq_of_take_eq e s t D hw k hp]
      apply ih
      intro j
      by_cases hpush : e.pushed k = []
      · by_cases hj : j = k
        · subst j
          simp [Effect.pop, hpush, depth] at bound ⊢
          have := bound k
          omega
        · simp [Effect.pop, hpush, Function.update, hj, depth] at bound ⊢
          have := bound j
          omega
      · simp [Effect.pop, hpush, depth] at bound ⊢
        have := bound j
        omega
  | load f q ih =>
      simp only [scan]
      exact ih (f v) e (by simpa [depth] using bound)
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [scan]
      by_cases h : f v
      · simp only [h, ↓reduceIte]
        apply ih₁
        intro k
        have hb := bound k
        simp [depth] at hb ⊢
        omega
      · simp only [h, ↓reduceIte]
        apply ih₂
        intro k
        have hb := bound k
        simp [depth] at hb ⊢
        omega
  | goto f => rfl
  | halt => rfl

theorem summarize_congr_window (q : Stmt Γ Λ σ) (v : σ)
    (s t : ∀ k, List (Γ k))
    (hw : ∀ k, (s k).take (depth q) = (t k).take (depth q)) :
    summarize q v s = summarize q v t := by
  apply scan_congr_window s t (depth q) hw q v Effect.empty
  intro k
  simp [Effect.empty]

end RegisterAutomata.PSpace.Hard.Window
