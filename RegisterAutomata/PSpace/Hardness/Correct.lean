import RegisterAutomata.PSpace.Hardness.Automaton

namespace RegisterAutomata.PSpace.Hard.Correct

open Turing
open Automaton
open scoped Classical

theorem run_unique_of_step_unique {alpha : Type} [LT alpha] {a q k c : Nat}
    (A : RegisterAutomata.Automaton a q k c) (cs : Fin c -> alpha)
    (hstep : forall s x t1 t2, Step A cs s x t1 -> Step A cs s x t2 -> t1 = t2) :
    forall {s word trace1 trace2 last1 last2},
      Run A cs s word trace1 last1 -> Run A cs s word trace2 last2 ->
        trace1 = trace2 /\ last1 = last2 := by
  intro s word
  induction word generalizing s with
  | nil =>
      intro trace1 trace2 last1 last2 hr1 hr2
      cases hr1
      cases hr2
      exact ⟨rfl, rfl⟩
  | cons x word ih =>
      intro trace1 trace2 last1 last2 hr1 hr2
      cases hr1 with
      | cons hs1 htail1 =>
          cases hr2 with
          | cons hs2 htail2 =>
              have ht := hstep _ _ _ _ hs1 hs2
              cases ht
              obtain ⟨htrace, hlast⟩ := ih htail1 htail2
              exact ⟨congrArg (List.cons _) htrace, hlast⟩

theorem unambiguous_of_step_unique {alpha : Type} [LT alpha] {a q k c : Nat}
    (A : RegisterAutomata.Automaton a q k c) (cs : Fin c -> alpha) (initial : alpha)
    (hstep : forall s x t1 t2, Step A cs s x t1 -> Step A cs s x t2 -> t1 = t2) :
    Unambiguous A cs initial := by
  intro word trace1 trace2 h1 h2
  obtain ⟨last1, hr1, -⟩ := h1
  obtain ⟨last2, hr2, -⟩ := h2
  exact (run_unique_of_step_unique A cs hstep hr1 hr2).1

@[simp] theorem all_eval {alpha : Type} [LT alpha] {k c : Nat}
    (cs : Fin c -> alpha) (input : alpha) (old new : Fin k -> alpha)
    (gs : List (Guard k c)) :
    (Automaton.all gs).eval cs input old new <->
      forall g, g ∈ gs -> g.eval cs input old new := by
  induction gs with
  | nil =>
      change True <-> forall g, g ∈ ([] : List (Guard k c)) -> g.eval cs input old new
      simp
  | cons g gs ih =>
      simp only [Automaton.all, Guard.eval, List.mem_cons, forall_eq_or_imp, ih]

@[simp] theorem any_eval {alpha : Type} [LinearOrder alpha] {k c : Nat}
    (cs : Fin c -> alpha) (input : alpha) (old new : Fin k -> alpha)
    (gs : List (Guard k c)) :
    (Automaton.any gs).eval cs input old new <->
      exists g, g ∈ gs /\ g.eval cs input old new := by
  classical
  rw [Automaton.any, Guard.eval, all_eval]
  constructor
  · intro hn
    by_contra hnone
    apply hn
    intro ng hng
    obtain ⟨g, hmem, rfl⟩ := List.mem_map.mp hng
    exact fun hg => hnone ⟨g, hmem, hg⟩
  · rintro ⟨g, hmem, hg⟩ hall
    exact (hall (.neg g) (List.mem_map.mpr ⟨g, hmem, rfl⟩)) hg

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (tm : FinTM2) [∀ k, Fintype (tm.Γ k)]

theorem symbolCode_injective (k : tm.K) :
    Function.Injective (Automaton.symbolCode tm k) := by
  intro a b hab
  apply (Fintype.equivFin (tm.Γ k)).injective
  apply Fin.ext
  exact congrArg (fun z : Fin (Automaton.G tm) => z.val) hab

theorem windowGuard_eval_injective {P D : ℕ}
    (h : ∀ k : tm.K, Fin (P + 1))
    (w₁ w₂ : Automaton.Windows tm D h) (input : ℤ)
    (old new₁ new₂ : Fin (Automaton.R tm P) → ℤ)
    (hw₁ : (Automaton.windowGuard tm h w₁).eval (Automaton.constants tm) input old new₁)
    (hw₂ : (Automaton.windowGuard tm h w₂).eval (Automaton.constants tm) input old new₂) :
    w₁ = w₂ := by
  rw [Automaton.windowGuard, all_eval] at hw₁ hw₂
  funext k
  apply List.Vector.ext
  intro r
  let ki := Automaton.kEquiv tm k
  have outer₁ := hw₁ _ (List.mem_ofFn.mpr ⟨ki, rfl⟩)
  have outer₂ := hw₂ _ (List.mem_ofFn.mpr ⟨ki, rfl⟩)
  have row₁ : (Automaton.windowRowGuard tm h w₁ k).eval
      (Automaton.constants tm) input old new₁ := by
    simpa [ki] using outer₁
  have row₂ : (Automaton.windowRowGuard tm h w₂ k).eval
      (Automaton.constants tm) input old new₂ := by
    simpa [ki] using outer₂
  rw [Automaton.windowRowGuard, all_eval] at row₁ row₂
  have inner₁ := row₁ _ (List.mem_ofFn.mpr ⟨r, rfl⟩)
  have inner₂ := row₂ _ (List.mem_ofFn.mpr ⟨r, rfl⟩)
  simp only [Guard.eval, Term.eval, Automaton.constants] at inner₁ inner₂
  apply symbolCode_injective tm k
  apply Fin.ext
  exact_mod_cast inner₁.symm.trans inner₂

theorem keepAll_eval_iff {P : ℕ} (input : ℤ)
    (old new : Fin (Automaton.R tm P) → ℤ) :
    Automaton.keepAll.eval (Automaton.constants tm) input old new ↔ new = old := by
  rw [Automaton.keepAll, all_eval]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    Automaton.keepRegister, Guard.eval, Term.eval]
  exact funext_iff.symm

theorem updatedRegisterGuard_eval_unique {P : ℕ}
    (h : ∀ k : tm.K, Fin (P + 1)) (e : Window.Effect tm.Γ) (input : ℤ)
    (old new₁ new₂ : Fin (Automaton.R tm P) → ℤ)
    (hn₁ : (Automaton.updatedRegisterGuard tm h e).eval
      (Automaton.constants tm) input old new₁)
    (hn₂ : (Automaton.updatedRegisterGuard tm h e).eval
      (Automaton.constants tm) input old new₂) : new₁ = new₂ := by
  rw [Automaton.updatedRegisterGuard, all_eval] at hn₁ hn₂
  funext i
  have hi₁ := hn₁ _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hi₂ := hn₂ _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hidx : Automaton.registerIndex tm ((Automaton.registerEquiv tm P).symm i).1
      ((Automaton.registerEquiv tm P).symm i).2 = i :=
    Equiv.apply_symm_apply (Automaton.registerEquiv tm P) i
  unfold Automaton.updatedRegisterAtom at hi₁ hi₂
  dsimp only at hi₁ hi₂
  split at hi₁
  · split at hi₂
    · simp only [Automaton.keepRegister, Guard.eval, Term.eval] at hi₁ hi₂
      simpa only [hidx] using hi₁.trans hi₂.symm
    · contradiction
  · split at hi₂
    · contradiction
    · split at hi₁
      · split at hi₂
        · simp only [Automaton.setRegister, Guard.eval, Term.eval,
            Automaton.constants] at hi₁ hi₂
          simpa only [hidx] using hi₁.trans hi₂.symm
        · contradiction
      · split at hi₂
        · contradiction
        · simp only [Automaton.keepRegister, Guard.eval, Term.eval] at hi₁ hi₂
          simpa only [hidx] using hi₁.trans hi₂.symm

theorem simulationCase_window {P : ℕ} (l : tm.Λ) (v : tm.σ)
    (h : ∀ k : tm.K, Fin (P + 1)) (target : Automaton.Control tm P)
    (w : Automaton.Windows tm (Window.depth (tm.m l)) h)
    (input : ℤ) (old new : Fin (Automaton.R tm P) → ℤ)
    (hg : (Automaton.simulationCaseGuard tm l v h target w).eval
      (Automaton.constants tm) input old new) :
    (Automaton.windowGuard tm h w).eval (Automaton.constants tm) input old new := by
  unfold Automaton.simulationCaseGuard at hg
  dsimp only at hg
  split at hg
  · split at hg
    · exact hg.1
    · simp [Automaton.falseGuard, Guard.eval] at hg
  · split at hg
    · exact hg.1
    · simp [Automaton.falseGuard, Guard.eval] at hg

theorem simulationCase_unique {P : ℕ} (l : tm.Λ) (v : tm.σ)
    (h : ∀ k : tm.K, Fin (P + 1))
    (target₁ target₂ : Automaton.Control tm P)
    (w₁ w₂ : Automaton.Windows tm (Window.depth (tm.m l)) h)
    (input : ℤ) (old new₁ new₂ : Fin (Automaton.R tm P) → ℤ)
    (hg₁ : (Automaton.simulationCaseGuard tm l v h target₁ w₁).eval
      (Automaton.constants tm) input old new₁)
    (hg₂ : (Automaton.simulationCaseGuard tm l v h target₂ w₂).eval
      (Automaton.constants tm) input old new₂) :
    target₁ = target₂ ∧ new₁ = new₂ := by
  have hw := windowGuard_eval_injective tm h w₁ w₂ input old new₁ new₂
    (simulationCase_window tm l v h target₁ w₁ input old new₁ hg₁)
    (simulationCase_window tm l v h target₂ w₂ input old new₂ hg₂)
  subst w₂
  unfold Automaton.simulationCaseGuard at hg₁ hg₂
  dsimp only at hg₁ hg₂
  split at hg₁ <;> split at hg₁ <;>
    split at hg₂ <;> split at hg₂ <;>
    simp_all [Automaton.falseGuard, Guard.eval]
  · exact updatedRegisterGuard_eval_unique tm h _ input old new₁ new₂ hg₁.2 hg₂.2
  · exact (keepAll_eval_iff tm input old new₁).mp hg₁.2 |>.trans
      ((keepAll_eval_iff tm input old new₂).mp hg₂.2).symm

theorem simulationGuard_unique {P : ℕ} (l : tm.Λ) (v : tm.σ)
    (h : ∀ k : tm.K, Fin (P + 1))
    (target₁ target₂ : Automaton.Control tm P) (input : ℤ)
    (old new₁ new₂ : Fin (Automaton.R tm P) → ℤ)
    (hg₁ : (Automaton.simulationGuard tm l v h target₁).eval
      (Automaton.constants tm) input old new₁)
    (hg₂ : (Automaton.simulationGuard tm l v h target₂).eval
      (Automaton.constants tm) input old new₂) :
    target₁ = target₂ ∧ new₁ = new₂ := by
  rw [Automaton.simulationGuard, any_eval] at hg₁ hg₂
  obtain ⟨_, hm₁, he₁⟩ := hg₁
  obtain ⟨w₁, _, rfl⟩ := List.mem_map.mp hm₁
  obtain ⟨_, hm₂, he₂⟩ := hg₂
  obtain ⟨w₂, _, rfl⟩ := List.mem_map.mp hm₂
  exact simulationCase_unique tm l v h target₁ target₂ w₁ w₂ input old new₁ new₂ he₁ he₂

theorem startGuard_eval_unique {P : ℕ} (eIn : tm.Γ tm.k₀ ≃ Bool)
    (x : List Bool) (input : ℤ)
    (old new₁ new₂ : Fin (Automaton.R tm P) → ℤ)
    (hg₁ : (Automaton.startGuard tm eIn P x).eval
      (Automaton.constants tm) input old new₁)
    (hg₂ : (Automaton.startGuard tm eIn P x).eval
      (Automaton.constants tm) input old new₂) : new₁ = new₂ := by
  rw [Automaton.startGuard, all_eval] at hg₁ hg₂
  funext i
  have hi₁ := hg₁ _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hi₂ := hg₂ _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  simp only [Automaton.setRegister, Guard.eval, Term.eval, Automaton.constants] at hi₁ hi₂
  exact hi₁.trans hi₂.symm

theorem haltedCondition_eval_congr_new {P : ℕ} (eOut : tm.Γ tm.k₁ ≃ Bool)
    (h : ∀ k : tm.K, Fin (P + 1)) (input : ℤ)
    (old new₁ new₂ : Fin (Automaton.R tm P) → ℤ) :
    (Automaton.haltedCondition tm eOut h).eval (Automaton.constants tm) input old new₁ ↔
      (Automaton.haltedCondition tm eOut h).eval (Automaton.constants tm) input old new₂ := by
  unfold Automaton.haltedCondition
  split <;> rfl

theorem haltedGuard_unique {P : ℕ} (eOut : tm.Γ tm.k₁ ≃ Bool)
    (h : ∀ k : tm.K, Fin (P + 1))
    (target₁ target₂ : Automaton.Control tm P) (input : ℤ)
    (old new₁ new₂ : Fin (Automaton.R tm P) → ℤ)
    (hg₁ : (Automaton.haltedGuard tm eOut h target₁).eval
      (Automaton.constants tm) input old new₁)
    (hg₂ : (Automaton.haltedGuard tm eOut h target₂).eval
      (Automaton.constants tm) input old new₂) :
    target₁ = target₂ ∧ new₁ = new₂ := by
  by_cases h₁a : target₁ = .accept
  · simp [Automaton.haltedGuard, h₁a, Guard.eval] at hg₁
    by_cases h₂a : target₂ = .accept
    · simp [Automaton.haltedGuard, h₂a, Guard.eval] at hg₂
      exact ⟨h₁a.trans h₂a.symm,
        (keepAll_eval_iff tm input old new₁).mp hg₁.2 |>.trans
          ((keepAll_eval_iff tm input old new₂).mp hg₂.2).symm⟩
    · by_cases h₂r : target₂ = .reject
      · simp [Automaton.haltedGuard, h₂a, h₂r, Guard.eval] at hg₂
        exact False.elim (hg₂.1 ((haltedCondition_eval_congr_new tm eOut h input old new₁ new₂).mp hg₁.1))
      · simp [Automaton.haltedGuard, h₂a, h₂r, Automaton.falseGuard, Guard.eval] at hg₂
  · by_cases h₁r : target₁ = .reject
    · simp [Automaton.haltedGuard, h₁a, h₁r, Guard.eval] at hg₁
      by_cases h₂a : target₂ = .accept
      · simp [Automaton.haltedGuard, h₂a, Guard.eval] at hg₂
        exact False.elim (hg₁.1 ((haltedCondition_eval_congr_new tm eOut h input old new₁ new₂).mpr hg₂.1))
      · by_cases h₂r : target₂ = .reject
        · simp [Automaton.haltedGuard, h₂a, h₂r, Guard.eval] at hg₂
          exact ⟨h₁r.trans h₂r.symm,
            (keepAll_eval_iff tm input old new₁).mp hg₁.2 |>.trans
              ((keepAll_eval_iff tm input old new₂).mp hg₂.2).symm⟩
        · simp [Automaton.haltedGuard, h₂a, h₂r, Automaton.falseGuard, Guard.eval] at hg₂
    · simp [Automaton.haltedGuard, h₁a, h₁r, Automaton.falseGuard, Guard.eval] at hg₁

theorem transitionGuard_unique (eIn : tm.Γ tm.k₀ ≃ Bool)
    (eOut : tm.Γ tm.k₁ ≃ Bool) (P : ℕ) (x : List Bool) (hn : x.length ≤ P)
    (source target₁ target₂ : Automaton.Control tm P) (input : ℤ)
    (old new₁ new₂ : Fin (Automaton.R tm P) → ℤ)
    (hg₁ : (Automaton.transitionGuard tm eIn eOut P x hn source target₁).eval
      (Automaton.constants tm) input old new₁)
    (hg₂ : (Automaton.transitionGuard tm eIn eOut P x hn source target₂).eval
      (Automaton.constants tm) input old new₂) :
    target₁ = target₂ ∧ new₁ = new₂ := by
  cases source with
  | start =>
      let expected := Automaton.Control.sim (some tm.main) tm.initialState
        (Automaton.initialHeight tm P x.length hn)
      by_cases h₁ : target₁ = expected
      · simp [Automaton.transitionGuard, expected, h₁] at hg₁
        by_cases h₂ : target₂ = expected
        · simp [Automaton.transitionGuard, expected, h₂] at hg₂
          exact ⟨h₁.trans h₂.symm,
            startGuard_eval_unique tm eIn x input old new₁ new₂ hg₁ hg₂⟩
        · simp [Automaton.transitionGuard, expected, h₂,
            Automaton.falseGuard, Guard.eval] at hg₂
      · simp [Automaton.transitionGuard, expected, h₁,
          Automaton.falseGuard, Guard.eval] at hg₁
  | accept =>
      by_cases h₁ : target₁ = .accept
      · simp [Automaton.transitionGuard, h₁] at hg₁
        by_cases h₂ : target₂ = .accept
        · simp [Automaton.transitionGuard, h₂] at hg₂
          exact ⟨h₁.trans h₂.symm,
            (keepAll_eval_iff tm input old new₁).mp hg₁ |>.trans
              ((keepAll_eval_iff tm input old new₂).mp hg₂).symm⟩
        · simp [Automaton.transitionGuard, h₂, Automaton.falseGuard, Guard.eval] at hg₂
      · simp [Automaton.transitionGuard, h₁, Automaton.falseGuard, Guard.eval] at hg₁
  | reject =>
      by_cases h₁ : target₁ = .reject
      · simp [Automaton.transitionGuard, h₁] at hg₁
        by_cases h₂ : target₂ = .reject
        · simp [Automaton.transitionGuard, h₂] at hg₂
          exact ⟨h₁.trans h₂.symm,
            (keepAll_eval_iff tm input old new₁).mp hg₁ |>.trans
              ((keepAll_eval_iff tm input old new₂).mp hg₂).symm⟩
        · simp [Automaton.transitionGuard, h₂, Automaton.falseGuard, Guard.eval] at hg₂
      · simp [Automaton.transitionGuard, h₁, Automaton.falseGuard, Guard.eval] at hg₁
  | sim label var height =>
      cases label with
      | none => exact haltedGuard_unique tm eOut height target₁ target₂ input old new₁ new₂ hg₁ hg₂
      | some l => exact simulationGuard_unique tm l var height target₁ target₂ input old new₁ new₂ hg₁ hg₂

theorem reducedAutomaton_step_unique (eIn : tm.Γ tm.k₀ ≃ Bool)
    (eOut : tm.Γ tm.k₁ ≃ Bool) (P : ℕ) (x : List Bool) (hn : x.length ≤ P) :
    ∀ s letter t₁ t₂,
      Step (Automaton.reducedAutomaton tm eIn eOut P x hn) (Automaton.constants tm) s letter t₁ →
      Step (Automaton.reducedAutomaton tm eIn eOut P x hn) (Automaton.constants tm) s letter t₂ →
      t₁ = t₂ := by
  intro s letter t₁ t₂ hs₁ hs₂
  have hu := transitionGuard_unique tm eIn eOut P x hn
    ((Automaton.controlEquiv tm P).symm s.1)
    ((Automaton.controlEquiv tm P).symm t₁.1)
    ((Automaton.controlEquiv tm P).symm t₂.1)
    letter.2 s.2 t₁.2 t₂.2 (by simpa [Step, Automaton.reducedAutomaton] using hs₁)
      (by simpa [Step, Automaton.reducedAutomaton] using hs₂)
  apply Prod.ext
  · apply (Automaton.controlEquiv tm P).symm.injective
    exact hu.1
  · exact hu.2

theorem reducedAutomaton_unambiguous (eIn : tm.Γ tm.k₀ ≃ Bool)
    (eOut : tm.Γ tm.k₁ ≃ Bool) (P : ℕ) (x : List Bool) (hn : x.length ≤ P) :
    Unambiguous (Automaton.reducedAutomaton tm eIn eOut P x hn)
      (Automaton.constants tm) (0 : ℤ) :=
  unambiguous_of_step_unique _ _ _ (reducedAutomaton_step_unique tm eIn eOut P x hn)

theorem red_unambiguous (eIn : tm.Γ tm.k₀ ≃ Bool)
    (eOut : tm.Γ tm.k₁ ≃ Bool) (p : Polynomial ℕ) (yes : List Bool → Prop)
    (hdec : DecidesInSpace tm eIn eOut p (fun _ => True) yes) (x : List Bool) :
    (Automaton.red tm eIn eOut p yes hdec x).Unambiguous := by
  unfold Automaton.red IntegerInput.Unambiguous
  dsimp only
  exact reducedAutomaton_unambiguous tm eIn eOut (p.eval x.length) x
    (Automaton.input_length_le_bound tm eIn eOut p yes hdec x)

abbrev StackBound (P : ℕ) (c : tm.Cfg) : Prop :=
  ∀ k, (c.stk k).length ≤ P

def heightOf {P : ℕ} {c : tm.Cfg} (hb : StackBound tm P c) :
    ∀ k : tm.K, Fin (P + 1) :=
  fun k => ⟨(c.stk k).length, by have := hb k; omega⟩

def bottomSymbol {k : tm.K} (s : List (tm.Γ k)) (j : Fin s.length) : tm.Γ k :=
  s.get ⟨s.length - 1 - j.val, by have := j.isLt; omega⟩

theorem bottomSymbol_of_topIndex {k : tm.K} (s : List (tm.Γ k)) (r : Fin s.length) :
    bottomSymbol tm s ⟨s.length - 1 - r.val, by have := r.isLt; omega⟩ = s.get r := by
  unfold bottomSymbol
  congr 1
  apply Fin.ext
  change s.length - 1 - (s.length - 1 - r.val) = r.val
  have := r.isLt
  omega

theorem bottomSymbol_append_drop_left {k : tm.K} (pushed old : List (tm.Γ k))
    (pops j : ℕ) (hj : j < old.length - pops) :
    bottomSymbol tm (pushed ++ old.drop pops)
      ⟨j, by simp; omega⟩ = bottomSymbol tm old ⟨j, by omega⟩ := by
  unfold bottomSymbol
  simp only [List.length_append, List.length_drop]
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_right]
  · rw [List.getElem_drop]
    congr 1
    have hpops : pops ≤ old.length := by omega
    have hold : old.length = pops + (old.length - pops) := by omega
    have hindex : pushed.length ≤
        pushed.length + (old.length - pops) - 1 - j := by omega
    omega
  · omega

theorem bottomSymbol_append_drop_right {k : tm.K} (pushed old : List (tm.Γ k))
    (pops j : ℕ) (hleft : old.length - pops ≤ j)
    (hj : j < old.length - pops + pushed.length) :
    bottomSymbol tm (pushed ++ old.drop pops)
      ⟨j, by simp; omega⟩ =
      pushed.get ⟨pushed.length - 1 - (j - (old.length - pops)), by
        have hpushed : 0 < pushed.length := by omega
        exact (Nat.sub_le _ _).trans_lt (Nat.sub_lt hpushed (by omega))⟩ := by
  unfold bottomSymbol
  simp only [List.length_append, List.length_drop]
  simp only [List.get_eq_getElem]
  have hpushed : 0 < pushed.length := by omega
  have hindex : pushed.length + (old.length - pops) - 1 - j =
      pushed.length - 1 - (j - (old.length - pops)) := by omega
  rw [List.getElem_append_left (by
    rw [hindex]
    exact (Nat.sub_le _ _).trans_lt (Nat.sub_lt hpushed (by omega)))]
  congr 1

def EncodesRegisters {P : ℕ} (c : tm.Cfg) (hb : StackBound tm P c)
    (registers : Fin (Automaton.R tm P) → ℤ) : Prop :=
  ∀ (k : tm.K) (j : Fin (c.stk k).length),
    registers (Automaton.registerIndex tm k ⟨j.val, lt_of_lt_of_le j.isLt (hb k)⟩) =
      (Automaton.symbolCode tm k (bottomSymbol tm (c.stk k) j) : ℕ)

def EncodesCfg {P : ℕ} (c : tm.Cfg)
    (control : Automaton.Control tm P) (registers : Fin (Automaton.R tm P) → ℤ) : Prop :=
  ∃ hb : StackBound tm P c,
    control = .sim c.l c.var (heightOf tm hb) ∧ EncodesRegisters tm c hb registers

theorem stackBound_of_cfgSpace {P : ℕ} {c : tm.Cfg} (hsp : cfgSpace tm c ≤ P) :
    StackBound tm P c := by
  unfold cfgSpace at hsp
  intro k
  exact (Finset.single_le_sum (s := Finset.univ)
    (f := fun j : tm.K => (c.stk j).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans hsp

def initialRegisters (eIn : tm.Γ tm.k₀ ≃ Bool) (P : ℕ) (x : List Bool) :
    Fin (Automaton.R tm P) → ℤ :=
  fun i => (Automaton.inputRegisterValue tm eIn P x ((Automaton.registerEquiv tm P).symm i) : ℕ)

theorem startGuard_eval_initialRegisters (eIn : tm.Γ tm.k₀ ≃ Bool)
    (P : ℕ) (x : List Bool) (input : ℤ)
    (old : Fin (Automaton.R tm P) → ℤ) :
    (Automaton.startGuard tm eIn P x).eval (Automaton.constants tm) input old
      (initialRegisters tm eIn P x) := by
  rw [Automaton.startGuard, all_eval]
  intro g hg
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
  simp [Automaton.setRegister, Guard.eval, Term.eval, Automaton.constants, initialRegisters]

theorem start_step (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)
    (P : ℕ) (x : List Bool) (hn : x.length ≤ P) (input : ℤ)
    (old : Fin (Automaton.R tm P) → ℤ) :
    Step (Automaton.reducedAutomaton tm eIn eOut P x hn) (Automaton.constants tm)
      ((Automaton.controlEquiv tm P) .start, old) (0, input)
      ((Automaton.controlEquiv tm P)
        (.sim (some tm.main) tm.initialState (Automaton.initialHeight tm P x.length hn)),
        initialRegisters tm eIn P x) := by
  simp only [Step, Automaton.reducedAutomaton, Equiv.symm_apply_apply]
  rw [Automaton.transitionGuard]
  simp only [reduceCtorEq, ↓reduceIte]
  exact startGuard_eval_initialRegisters tm eIn P x input old

def initStackBound (eIn : tm.Γ tm.k₀ ≃ Bool) {P : ℕ} (x : List Bool)
    (hn : x.length ≤ P) : StackBound tm P (initList tm (x.map eIn.symm)) := by
  intro k
  by_cases hk : k = tm.k₀
  · subst k
    simpa [initList] using hn
  · simp [initList, hk]

theorem initialHeight_eq_heightOf (eIn : tm.Γ tm.k₀ ≃ Bool) {P : ℕ}
    (x : List Bool) (hn : x.length ≤ P) :
    Automaton.initialHeight tm P x.length hn = heightOf tm (initStackBound tm eIn x hn) := by
  funext k
  apply Fin.ext
  by_cases hk : k = tm.k₀
  · subst k
    simp [Automaton.initialHeight, heightOf, initList]
  · simp [Automaton.initialHeight, heightOf, initList, hk]

theorem initialRegisters_encodes (eIn : tm.Γ tm.k₀ ≃ Bool) {P : ℕ}
    (x : List Bool) (hn : x.length ≤ P) :
    EncodesRegisters tm (initList tm (x.map eIn.symm)) (initStackBound tm eIn x hn)
      (initialRegisters tm eIn P x) := by
  intro k j
  by_cases hk : k = tm.k₀
  · subst k
    have hj : j.val < x.length := by simpa [initList] using j.isLt
    simp [initialRegisters, Automaton.inputRegisterValue, Automaton.registerIndex,
      bottomSymbol, initList, hj]
  · have hempty : (initList tm (x.map eIn.symm) : tm.Cfg).stk k = [] := by
      simp [initList, hk]
    rw [hempty] at j
    exact Fin.elim0 j

theorem initial_encodes (eIn : tm.Γ tm.k₀ ≃ Bool) {P : ℕ}
    (x : List Bool) (hn : x.length ≤ P) :
    EncodesCfg tm (initList tm (x.map eIn.symm))
      (.sim (some tm.main) tm.initialState (Automaton.initialHeight tm P x.length hn))
      (initialRegisters tm eIn P x) := by
  refine ⟨initStackBound tm eIn x hn, ?_, initialRegisters_encodes tm eIn x hn⟩
  simp only [initList]
  exact congrArg (fun h => Automaton.Control.sim (some tm.main) tm.initialState h)
    (initialHeight_eq_heightOf tm eIn x hn)

def cfgWindow {P D : ℕ} (c : tm.Cfg) (hb : StackBound tm P c) :
    Automaton.Windows tm D (heightOf tm hb) :=
  fun k => ⟨(c.stk k).take D, by simp [heightOf]⟩

theorem windowStacks_cfgWindow {P D : ℕ} (c : tm.Cfg) (hb : StackBound tm P c) :
    Automaton.windowStacks tm (cfgWindow tm c hb : Automaton.Windows tm D (heightOf tm hb)) =
      fun k => (c.stk k).take D := by
  rfl

theorem summary_cfgWindow {P : ℕ} (c : tm.Cfg) (hb : StackBound tm P c)
    (l : tm.Λ) (hl : c.l = some l) :
    Automaton.summaryFor tm l c.var (heightOf tm hb)
      (cfgWindow tm c hb : Automaton.Windows tm (Window.depth (tm.m l)) (heightOf tm hb)) =
      Window.summarize (tm.m l) c.var c.stk := by
  apply Window.summarize_congr_window
  intro k
  simp [Automaton.windowStacks, cfgWindow]

theorem windowGuard_cfg {P D : ℕ} (c : tm.Cfg) (hb : StackBound tm P c)
    (registers newRegisters : Fin (Automaton.R tm P) → ℤ)
    (henc : EncodesRegisters tm c hb registers) (input : ℤ) :
    (Automaton.windowGuard tm (heightOf tm hb)
      (cfgWindow tm c hb : Automaton.Windows tm D (heightOf tm hb))).eval
      (Automaton.constants tm) input registers newRegisters := by
  rw [Automaton.windowGuard, all_eval]
  intro row hrow
  obtain ⟨ki, rfl⟩ := List.mem_ofFn.mp hrow
  let k := (Automaton.kEquiv tm).symm ki
  rw [Automaton.windowRowGuard, all_eval]
  intro atom hatom
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hatom
  simp only [Guard.eval, Term.eval, Automaton.constants]
  have hrlen : r.val < (c.stk k).length := by
    exact lt_of_lt_of_le r.isLt (min_le_right D (c.stk k).length)
  have hrD : r.val < D := lt_of_lt_of_le r.isLt (min_le_left D (c.stk k).length)
  let j : Fin (c.stk k).length := ⟨(c.stk k).length - 1 - r.val, by
    omega⟩
  have he := henc k j
  rw [show (⟨(heightOf tm hb k).val - 1 - r.val, by
      have := r.isLt
      have := (heightOf tm hb k).isLt
      omega⟩ : Fin P) =
      ⟨j.val, lt_of_lt_of_le j.isLt (hb k)⟩ by apply Fin.ext; rfl]
  rw [he]
  have hsym : bottomSymbol tm (c.stk k) j =
      (cfgWindow tm c hb k).get r := by
    rw [show bottomSymbol tm (c.stk k) j =
      (c.stk k).get ⟨r.val, hrlen⟩ by
        simpa [j] using bottomSymbol_of_topIndex tm (c.stk k) ⟨r.val, hrlen⟩]
    change (c.stk k)[r.val]'hrlen = ((c.stk k).take D)[r.val]'(by
      rw [List.length_take, Nat.lt_min]
      exact ⟨hrD, hrlen⟩)
    exact (List.getElem_take (xs := c.stk k) (j := D) (i := r.val)).symm
  rw [hsym]

def nextRegisterValue {P : ℕ} (old : Fin (Automaton.R tm P) → ℤ)
    (h : ∀ k : tm.K, Fin (P + 1)) (e : Window.Effect tm.Γ) :
    Automaton.Register tm P → ℤ
  | ⟨k, j⟩ =>
      let surviving := (h k).val - e.pops k
      if j.val < surviving then old (Automaton.registerIndex tm k j)
      else if hp : j.val - surviving < (e.pushed k).length then
        let index := (e.pushed k).length - 1 - (j.val - surviving)
        (Automaton.symbolCode tm k ((e.pushed k).get ⟨index, by omega⟩) : ℕ)
      else old (Automaton.registerIndex tm k j)

def nextRegisters {P : ℕ} (old : Fin (Automaton.R tm P) → ℤ)
    (h : ∀ k : tm.K, Fin (P + 1)) (e : Window.Effect tm.Γ) :
    Fin (Automaton.R tm P) → ℤ :=
  fun i => nextRegisterValue tm old h e ((Automaton.registerEquiv tm P).symm i)

theorem nextRegisters_registerIndex {P : ℕ}
    (old : Fin (Automaton.R tm P) → ℤ)
    (h : ∀ k : tm.K, Fin (P + 1)) (e : Window.Effect tm.Γ)
    (k : tm.K) (j : Fin P) :
    nextRegisters tm old h e (Automaton.registerIndex tm k j) =
      if j.val < (h k).val - e.pops k then
        old (Automaton.registerIndex tm k j)
      else if hp : j.val - ((h k).val - e.pops k) < (e.pushed k).length then
        let index := (e.pushed k).length - 1 - (j.val - ((h k).val - e.pops k))
        (Automaton.symbolCode tm k ((e.pushed k).get ⟨index, by omega⟩) : ℕ)
      else old (Automaton.registerIndex tm k j) := by
  unfold nextRegisters Automaton.registerIndex
  rw [Equiv.symm_apply_apply]
  rfl

theorem updatedRegisterGuard_nextRegisters {P : ℕ}
    (old : Fin (Automaton.R tm P) → ℤ) (h : ∀ k : tm.K, Fin (P + 1))
    (e : Window.Effect tm.Γ) (input : ℤ) :
    (Automaton.updatedRegisterGuard tm h e).eval (Automaton.constants tm) input old
      (nextRegisters tm old h e) := by
  rw [Automaton.updatedRegisterGuard, all_eval]
  intro g hg
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
  rcases hri : (Automaton.registerEquiv tm P).symm i with ⟨k, j⟩
  have hi : Automaton.registerIndex tm k j = i := by
    unfold Automaton.registerIndex
    rw [← hri]
    exact Equiv.apply_symm_apply (Automaton.registerEquiv tm P) i
  unfold Automaton.updatedRegisterAtom
  dsimp only
  split
  · simp only [Automaton.keepRegister, Guard.eval, Term.eval]
    rw [nextRegisters_registerIndex]
    simp_all
  · split
    · simp only [Automaton.setRegister, Guard.eval, Term.eval, Automaton.constants]
      rw [nextRegisters_registerIndex]
      simp_all
    · simp only [Automaton.keepRegister, Guard.eval, Term.eval]
      rw [nextRegisters_registerIndex]
      simp_all

theorem simulationCaseGuard_cfg {P : ℕ} (c c' : tm.Cfg)
    (hb : StackBound tm P c) (hb' : StackBound tm P c')
    (registers : Fin (Automaton.R tm P) → ℤ)
    (henc : EncodesRegisters tm c hb registers) (l : tm.Λ) (hl : c.l = some l)
    (hstep : tm.step c = some c') (input : ℤ) :
    let w : Automaton.Windows tm (Window.depth (tm.m l)) (heightOf tm hb) := cfgWindow tm c hb
    let s := Automaton.summaryFor tm l c.var (heightOf tm hb) w
    (Automaton.simulationCaseGuard tm l c.var (heightOf tm hb)
      (.sim c'.l c'.var (heightOf tm hb')) w).eval
      (Automaton.constants tm) input registers
      (nextRegisters tm registers (heightOf tm hb) s.effect) := by
  dsimp only
  let w : Automaton.Windows tm (Window.depth (tm.m l)) (heightOf tm hb) := cfgWindow tm c hb
  let s := Automaton.summaryFor tm l c.var (heightOf tm hb) w
  have hsActual : s = Window.summarize (tm.m l) c.var c.stk := by
    exact summary_cfgWindow tm c hb l hl
  have haux : TM2.stepAux (tm.m l) c.var c.stk = c' := by
    change TM2.step tm.m c = some c' at hstep
    have hc : c = ⟨some l, c.var, c.stk⟩ := by
      cases c
      simp_all
    rw [hc] at hstep
    exact Option.some.inj hstep
  have hsummary := Window.summarize_correct (tm.m l) c.var c.stk
  rw [← hsActual] at hsummary
  have hcfg : c' = ⟨s.label, s.var,
      fun k => s.effect.pushed k ++ (c.stk k).drop (s.effect.pops k)⟩ :=
    haux.symm.trans hsummary
  have hok : ∀ k, (heightOf tm hb k).val - s.effect.pops k +
      (s.effect.pushed k).length ≤ P := by
    intro k
    have hk := congrArg (fun z : tm.Cfg => (z.stk k).length) hcfg
    simp only [heightOf, Fin.val_mk, List.length_append, List.length_drop] at hk ⊢
    calc
      (c.stk k).length - s.effect.pops k + (s.effect.pushed k).length =
          (s.effect.pushed k).length + ((c.stk k).length - s.effect.pops k) := Nat.add_comm _ _
      _ = (c'.stk k).length := hk.symm
      _ ≤ P := hb' k
  have hheight : Automaton.updatedHeight tm (heightOf tm hb) s.effect hok =
      heightOf tm hb' := by
    funext k
    apply Fin.ext
    have hk := congrArg (fun z : tm.Cfg => (z.stk k).length) hcfg
    simp only [List.length_append, List.length_drop] at hk
    change (c.stk k).length - s.effect.pops k + (s.effect.pushed k).length =
      (c'.stk k).length
    rw [Nat.add_comm]
    exact hk.symm
  have hcontrol : Automaton.Control.sim c'.l c'.var (heightOf tm hb') =
      .sim s.label s.var (Automaton.updatedHeight tm (heightOf tm hb) s.effect hok) := by
    have hlab := congrArg (fun z : tm.Cfg => z.l) hcfg
    have hvar := congrArg (fun z : tm.Cfg => z.var) hcfg
    simp only at hlab hvar
    rw [hlab, hvar, hheight]
  change (Automaton.simulationCaseGuard tm l c.var (heightOf tm hb)
    (.sim c'.l c'.var (heightOf tm hb')) w).eval
    (Automaton.constants tm) input registers
    (nextRegisters tm registers (heightOf tm hb) s.effect)
  unfold Automaton.simulationCaseGuard
  dsimp only
  change Guard.eval (Automaton.constants tm) input registers
    (nextRegisters tm registers (heightOf tm hb) s.effect)
    (if hok' : ∀ k, (heightOf tm hb k).val - s.effect.pops k +
        (s.effect.pushed k).length ≤ P then
      if Automaton.Control.sim c'.l c'.var (heightOf tm hb') =
          .sim s.label s.var (Automaton.updatedHeight tm (heightOf tm hb) s.effect hok') then
        .conj (Automaton.windowGuard tm (heightOf tm hb) w)
          (Automaton.updatedRegisterGuard tm (heightOf tm hb) s.effect)
      else Automaton.falseGuard
    else if Automaton.Control.sim c'.l c'.var (heightOf tm hb') = .reject then
      .conj (Automaton.windowGuard tm (heightOf tm hb) w) Automaton.keepAll
    else Automaton.falseGuard)
  rw [dif_pos hok, if_pos hcontrol]
  change (Automaton.windowGuard tm (heightOf tm hb) w).eval
      (Automaton.constants tm) input registers
        (nextRegisters tm registers (heightOf tm hb) s.effect) ∧
    (Automaton.updatedRegisterGuard tm (heightOf tm hb) s.effect).eval
      (Automaton.constants tm) input registers
        (nextRegisters tm registers (heightOf tm hb) s.effect)
  exact ⟨windowGuard_cfg tm c hb registers _ henc input,
    updatedRegisterGuard_nextRegisters tm registers (heightOf tm hb) s.effect input⟩

theorem nextRegisters_encodes {P : ℕ} (c c' : tm.Cfg)
    (hb : StackBound tm P c) (hb' : StackBound tm P c')
    (registers : Fin (Automaton.R tm P) → ℤ)
    (henc : EncodesRegisters tm c hb registers) (l : tm.Λ) (hl : c.l = some l)
    (hstep : tm.step c = some c') :
    let w : Automaton.Windows tm (Window.depth (tm.m l)) (heightOf tm hb) := cfgWindow tm c hb
    let s := Automaton.summaryFor tm l c.var (heightOf tm hb) w
    EncodesRegisters tm c' hb'
      (nextRegisters tm registers (heightOf tm hb) s.effect) := by
  dsimp only
  let w : Automaton.Windows tm (Window.depth (tm.m l)) (heightOf tm hb) := cfgWindow tm c hb
  let s := Automaton.summaryFor tm l c.var (heightOf tm hb) w
  have hsActual : s = Window.summarize (tm.m l) c.var c.stk := by
    exact summary_cfgWindow tm c hb l hl
  have haux : TM2.stepAux (tm.m l) c.var c.stk = c' := by
    change TM2.step tm.m c = some c' at hstep
    have hc : c = ⟨some l, c.var, c.stk⟩ := by
      cases c
      simp_all
    rw [hc] at hstep
    exact Option.some.inj hstep
  have hsummary := Window.summarize_correct (tm.m l) c.var c.stk
  rw [← hsActual] at hsummary
  have hcfg : c' = ⟨s.label, s.var,
      fun k => s.effect.pushed k ++ (c.stk k).drop (s.effect.pops k)⟩ :=
    haux.symm.trans hsummary
  clear haux hsummary hsActual
  subst c'
  intro k j
  have hjTotal : j.val < (c.stk k).length - s.effect.pops k +
      (s.effect.pushed k).length := by
    have := j.isLt
    simpa only [List.length_append, List.length_drop, Nat.add_comm] using this
  by_cases hjOld : j.val < (c.stk k).length - s.effect.pops k
  · let jo : Fin (c.stk k).length := ⟨j.val, by omega⟩
    have hold := henc k jo
    have hbottom : bottomSymbol tm
        (s.effect.pushed k ++ (c.stk k).drop (s.effect.pops k)) j =
        bottomSymbol tm (c.stk k) jo := by
      simpa only using bottomSymbol_append_drop_left tm (s.effect.pushed k) (c.stk k)
        (s.effect.pops k) j.val hjOld
    rw [nextRegisters_registerIndex]
    rw [if_pos (by simpa [heightOf, s, w] using hjOld)]
    rw [hbottom]
    simpa only [Automaton.registerIndex, jo] using hold
  · have hjNew : j.val - ((c.stk k).length - s.effect.pops k) <
        (s.effect.pushed k).length := by omega
    have hbottom : bottomSymbol tm
        (s.effect.pushed k ++ (c.stk k).drop (s.effect.pops k)) j =
        (s.effect.pushed k).get
          ⟨(s.effect.pushed k).length - 1 -
              (j.val - ((c.stk k).length - s.effect.pops k)), by
            exact (Nat.sub_le _ _).trans_lt (Nat.sub_lt (by omega) (by omega))⟩ := by
      simpa only using bottomSymbol_append_drop_right tm (s.effect.pushed k) (c.stk k)
        (s.effect.pops k) j.val (by omega) hjTotal
    rw [nextRegisters_registerIndex]
    rw [if_neg (by simpa [heightOf] using hjOld)]
    rw [dif_pos (by simpa [heightOf] using hjNew)]
    rw [hbottom]
    simp [heightOf, s, w]

theorem simulation_step {P : ℕ} (eIn : tm.Γ tm.k₀ ≃ Bool)
    (eOut : tm.Γ tm.k₁ ≃ Bool) (x : List Bool) (hn : x.length ≤ P)
    (c c' : tm.Cfg) (hb : StackBound tm P c) (hb' : StackBound tm P c')
    (registers : Fin (Automaton.R tm P) → ℤ)
    (henc : EncodesRegisters tm c hb registers) (l : tm.Λ) (hl : c.l = some l)
    (hstep : tm.step c = some c') (input : ℤ) :
    let w : Automaton.Windows tm (Window.depth (tm.m l)) (heightOf tm hb) := cfgWindow tm c hb
    let s := Automaton.summaryFor tm l c.var (heightOf tm hb) w
    Step (Automaton.reducedAutomaton tm eIn eOut P x hn) (Automaton.constants tm)
        ((Automaton.controlEquiv tm P) (.sim (some l) c.var (heightOf tm hb)), registers)
        (0, input)
        ((Automaton.controlEquiv tm P) (.sim c'.l c'.var (heightOf tm hb')),
          nextRegisters tm registers (heightOf tm hb) s.effect) ∧
      EncodesCfg tm c' (.sim c'.l c'.var (heightOf tm hb'))
        (nextRegisters tm registers (heightOf tm hb) s.effect) := by
  dsimp only
  let w : Automaton.Windows tm (Window.depth (tm.m l)) (heightOf tm hb) := cfgWindow tm c hb
  let s := Automaton.summaryFor tm l c.var (heightOf tm hb) w
  constructor
  · simp only [Step, Automaton.reducedAutomaton, Equiv.symm_apply_apply]
    rw [Automaton.transitionGuard]
    change (Automaton.simulationGuard tm l c.var (heightOf tm hb)
      (.sim c'.l c'.var (heightOf tm hb'))).eval
        (Automaton.constants tm) input registers
        (nextRegisters tm registers (heightOf tm hb) s.effect)
    rw [Automaton.simulationGuard, any_eval]
    refine ⟨Automaton.simulationCaseGuard tm l c.var (heightOf tm hb)
      (.sim c'.l c'.var (heightOf tm hb')) w, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨w, Finset.mem_toList.mpr (Finset.mem_univ w), rfl⟩
    · exact simulationCaseGuard_cfg tm c c' hb hb' registers henc l hl hstep input
  · exact ⟨hb', rfl, nextRegisters_encodes tm c c' hb hb' registers henc l hl hstep⟩

theorem Run.snoc {alpha : Type} [LT alpha] {a q k c : ℕ}
    {A : RegisterAutomata.Automaton a q k c} {cs : Fin c → alpha}
    {first last next : Configuration alpha q k} {word : List (Letter alpha a)}
    {trace : List (Configuration alpha q k)} {x : Letter alpha a}
    (hr : Run A cs first word trace last) (hs : Step A cs last x next) :
    Run A cs first (word ++ [x]) (trace ++ [next]) next := by
  induction hr with
  | nil _ => exact Run.cons hs (Run.nil _)
  | cons hhead htail ih => exact Run.cons hhead (ih hs)

theorem simulation_prefix {P : ℕ} (eIn : tm.Γ tm.k₀ ≃ Bool)
    (eOut : tm.Γ tm.k₁ ≃ Bool) (x : List Bool) (hn : x.length ≤ P)
    (hspace : ∀ t c, PSpace.run tm (x.map eIn.symm) t = some c →
      cfgSpace tm c ≤ P) {t : ℕ} {c : tm.Cfg}
    (hrun : PSpace.run tm (x.map eIn.symm) t = some c)
    (word : List (Letter ℤ 1)) (hlen : word.length = t) :
    ∃ (hb : StackBound tm P c) (registers : Fin (Automaton.R tm P) → ℤ)
        (trace : List (Configuration ℤ (Automaton.Q tm P) (Automaton.R tm P))),
      EncodesRegisters tm c hb registers ∧
      Run (Automaton.reducedAutomaton tm eIn eOut P x hn) (Automaton.constants tm)
        ((Automaton.controlEquiv tm P)
          (.sim (some tm.main) tm.initialState
            (Automaton.initialHeight tm P x.length hn)),
          initialRegisters tm eIn P x)
        word trace
        ((Automaton.controlEquiv tm P) (.sim c.l c.var (heightOf tm hb)), registers) := by
  induction t generalizing c word with
  | zero =>
      have hc : c = initList tm (x.map eIn.symm) := by
        exact (Option.some.inj ((PSpace.run_zero tm (x.map eIn.symm)).symm.trans hrun)).symm
      subst c
      have hnil : word = [] := List.eq_nil_of_length_eq_zero hlen
      subst word
      refine ⟨initStackBound tm eIn x hn, initialRegisters tm eIn P x, [],
        initialRegisters_encodes tm eIn x hn, ?_⟩
      simpa [initList, initialHeight_eq_heightOf tm eIn x hn] using
        (Run.nil (((Automaton.controlEquiv tm P)
          (.sim (some tm.main) tm.initialState
            (Automaton.initialHeight tm P x.length hn)),
          initialRegisters tm eIn P x)) :
          Run (Automaton.reducedAutomaton tm eIn eOut P x hn) (Automaton.constants tm)
            _ [] [] _)
  | succ t ih =>
      rw [PSpace.run_succ] at hrun
      obtain ⟨c₀, hprev, hstep⟩ := Option.bind_eq_some_iff.mp hrun
      obtain ⟨l, hl⟩ : ∃ l, c₀.l = some l := by
        cases hlabel : c₀.l with
        | none =>
            exfalso
            change TM2.step tm.m c₀ = some c at hstep
            cases c₀ with
            | mk label var stk => simp_all [TM2.step]
        | some l => exact ⟨l, rfl⟩
      have hne : word ≠ [] := by
        intro hempty
        subst word
        simp at hlen
      let last := word.getLast hne
      let word₀ := word.dropLast
      have hword : word₀ ++ [last] = word := by
        exact List.dropLast_append_getLast hne
      have hprefix : word₀.length = t := by
        rw [← hword] at hlen
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      obtain ⟨hb₀, registers₀, trace₀, henc₀, htrace₀⟩ :=
        ih hprev word₀ hprefix
      let hb : StackBound tm P c := stackBound_of_cfgSpace tm (hspace (t + 1) c (by
        rw [PSpace.run_succ, hprev]
        exact hstep))
      let w : Automaton.Windows tm (Window.depth (tm.m l)) (heightOf tm hb₀) :=
        cfgWindow tm c₀ hb₀
      let s := Automaton.summaryFor tm l c₀.var (heightOf tm hb₀) w
      let registers := nextRegisters tm registers₀ (heightOf tm hb₀) s.effect
      have hsim := simulation_step tm eIn eOut x hn c₀ c hb₀ hb registers₀
        henc₀ l hl hstep last.2
      have henc : EncodesRegisters tm c hb registers := by
        exact nextRegisters_encodes tm c₀ c hb₀ hb registers₀ henc₀ l hl hstep
      refine ⟨hb, registers,
        trace₀ ++ [((Automaton.controlEquiv tm P) (.sim c.l c.var (heightOf tm hb)),
          registers)], henc, ?_⟩
      rw [hl] at htrace₀
      rw [← hword]
      have hlast : last = ((0 : Fin 1), last.2) := by
        apply Prod.ext
        · exact Fin.eq_zero _
        · rfl
      rw [hlast]
      exact Run.snoc htrace₀ hsim.1

theorem haltedCondition_haltList_iff {P : ℕ} (eOut : tm.Γ tm.k₁ ≃ Bool)
    (b : Bool) (hb : StackBound tm P (haltList tm [eOut.symm b]))
    (registers newRegisters : Fin (Automaton.R tm P) → ℤ)
    (henc : EncodesRegisters tm (haltList tm [eOut.symm b]) hb registers)
    (input : ℤ) :
    (Automaton.haltedCondition tm eOut (heightOf tm hb)).eval
        (Automaton.constants tm) input registers newRegisters ↔ b = true := by
  have hheight : (heightOf tm hb tm.k₁).val = 1 := by
    simp [heightOf, haltList]
  rw [Automaton.haltedCondition, dif_pos hheight]
  simp only [Guard.eval, Term.eval, Automaton.constants]
  let jb : Fin ((haltList tm [eOut.symm b]).stk tm.k₁).length := ⟨0, by
    simp [haltList]⟩
  have hreg := henc tm.k₁ jb
  have hvalue : registers (Automaton.registerIndex tm tm.k₁
      ⟨0, by have := hb tm.k₁; simp [haltList] at this ⊢; omega⟩) =
      (Automaton.symbolCode tm tm.k₁ (eOut.symm b) : ℕ) := by
    simpa [jb, bottomSymbol, haltList] using hreg
  rw [hvalue]
  constructor
  · intro heq
    have hcode : Automaton.symbolCode tm tm.k₁ (eOut.symm b) =
        Automaton.symbolCode tm tm.k₁ (eOut.symm true) := by
      apply Fin.ext
      exact_mod_cast heq
    exact eOut.symm.injective (symbolCode_injective tm tm.k₁ hcode)
  · rintro rfl
    rfl

theorem halted_accept_step {P : ℕ} (eIn : tm.Γ tm.k₀ ≃ Bool)
    (eOut : tm.Γ tm.k₁ ≃ Bool) (x : List Bool) (hn : x.length ≤ P)
    (hb : StackBound tm P (haltList tm [eOut.symm true]))
    (registers : Fin (Automaton.R tm P) → ℤ)
    (henc : EncodesRegisters tm (haltList tm [eOut.symm true]) hb registers)
    (input : ℤ) :
    Step (Automaton.reducedAutomaton tm eIn eOut P x hn) (Automaton.constants tm)
      ((Automaton.controlEquiv tm P)
        (.sim none (haltList tm [eOut.symm true]).var (heightOf tm hb)), registers)
      (0, input) ((Automaton.controlEquiv tm P) .accept, registers) := by
  simp only [Step, Automaton.reducedAutomaton, Equiv.symm_apply_apply]
  rw [Automaton.transitionGuard, Automaton.haltedGuard, if_pos rfl]
  change (Automaton.haltedCondition tm eOut (heightOf tm hb)).eval
      (Automaton.constants tm) input registers registers ∧
    Automaton.keepAll.eval (Automaton.constants tm) input registers registers
  exact ⟨(haltedCondition_haltList_iff tm eOut true hb registers registers henc input).2 rfl,
    (keepAll_eval_iff tm input registers registers).2 rfl⟩

theorem halted_reject_step {P : ℕ} (eIn : tm.Γ tm.k₀ ≃ Bool)
    (eOut : tm.Γ tm.k₁ ≃ Bool) (x : List Bool) (hn : x.length ≤ P)
    (hb : StackBound tm P (haltList tm [eOut.symm false]))
    (registers : Fin (Automaton.R tm P) → ℤ)
    (henc : EncodesRegisters tm (haltList tm [eOut.symm false]) hb registers)
    (input : ℤ) :
    Step (Automaton.reducedAutomaton tm eIn eOut P x hn) (Automaton.constants tm)
      ((Automaton.controlEquiv tm P)
        (.sim none (haltList tm [eOut.symm false]).var (heightOf tm hb)), registers)
      (0, input) ((Automaton.controlEquiv tm P) .reject, registers) := by
  simp only [Step, Automaton.reducedAutomaton, Equiv.symm_apply_apply]
  rw [Automaton.transitionGuard, Automaton.haltedGuard, if_neg (by simp), if_pos rfl]
  change ¬ (Automaton.haltedCondition tm eOut (heightOf tm hb)).eval
      (Automaton.constants tm) input registers registers ∧
    Automaton.keepAll.eval (Automaton.constants tm) input registers registers
  exact ⟨fun hc => Bool.false_ne_true
      ((haltedCondition_haltList_iff tm eOut false hb registers registers henc input).1 hc),
    (keepAll_eval_iff tm input registers registers).2 rfl⟩

theorem Run.append {alpha : Type} [LT alpha] {a q k c : ℕ}
    {A : RegisterAutomata.Automaton a q k c} {cs : Fin c → alpha}
    {first middle last : Configuration alpha q k}
    {word₁ word₂ : List (Letter alpha a)}
    {trace₁ trace₂ : List (Configuration alpha q k)}
    (h₁ : Run A cs first word₁ trace₁ middle)
    (h₂ : Run A cs middle word₂ trace₂ last) :
    Run A cs first (word₁ ++ word₂) (trace₁ ++ trace₂) last := by
  induction h₁ with
  | nil _ => simpa using h₂
  | cons hstep htail ih => exact Run.cons hstep (ih h₂)

theorem run_some_of_le (input : List (tm.Γ tm.k₀)) {t u : ℕ} {c : tm.Cfg}
    (hrun : PSpace.run tm input u = some c) (htu : t ≤ u) :
    ∃ c₀, PSpace.run tm input t = some c₀ := by
  cases h : PSpace.run tm input t with
  | none =>
      have := PSpace.run_none_of_le tm input h htu
      rw [hrun] at this
      contradiction
  | some c₀ => exact ⟨c₀, rfl⟩

theorem accept_loop_step {P : ℕ} (eIn : tm.Γ tm.k₀ ≃ Bool)
    (eOut : tm.Γ tm.k₁ ≃ Bool) (x : List Bool) (hn : x.length ≤ P)
    (registers : Fin (Automaton.R tm P) → ℤ) (letter : Letter ℤ 1) :
    Step (Automaton.reducedAutomaton tm eIn eOut P x hn) (Automaton.constants tm)
      ((Automaton.controlEquiv tm P) .accept, registers) letter
      ((Automaton.controlEquiv tm P) .accept, registers) := by
  rcases letter with ⟨i, z⟩
  have hi : i = 0 := Fin.eq_zero i
  subst i
  simp only [Step, Automaton.reducedAutomaton, Equiv.symm_apply_apply]
  rw [Automaton.transitionGuard, if_pos rfl]
  exact (keepAll_eval_iff tm z registers registers).2 rfl

theorem reject_loop_step {P : ℕ} (eIn : tm.Γ tm.k₀ ≃ Bool)
    (eOut : tm.Γ tm.k₁ ≃ Bool) (x : List Bool) (hn : x.length ≤ P)
    (registers : Fin (Automaton.R tm P) → ℤ) (letter : Letter ℤ 1) :
    Step (Automaton.reducedAutomaton tm eIn eOut P x hn) (Automaton.constants tm)
      ((Automaton.controlEquiv tm P) .reject, registers) letter
      ((Automaton.controlEquiv tm P) .reject, registers) := by
  rcases letter with ⟨i, z⟩
  have hi : i = 0 := Fin.eq_zero i
  subst i
  simp only [Step, Automaton.reducedAutomaton, Equiv.symm_apply_apply]
  rw [Automaton.transitionGuard, if_pos rfl]
  exact (keepAll_eval_iff tm z registers registers).2 rfl

theorem accept_loop_run {P : ℕ} (eIn : tm.Γ tm.k₀ ≃ Bool)
    (eOut : tm.Γ tm.k₁ ≃ Bool) (x : List Bool) (hn : x.length ≤ P)
    (registers : Fin (Automaton.R tm P) → ℤ) (word : List (Letter ℤ 1)) :
    ∃ trace, Run (Automaton.reducedAutomaton tm eIn eOut P x hn) (Automaton.constants tm)
      ((Automaton.controlEquiv tm P) .accept, registers) word trace
      ((Automaton.controlEquiv tm P) .accept, registers) := by
  induction word with
  | nil => exact ⟨[], Run.nil _⟩
  | cons letter word ih =>
      obtain ⟨trace, htrace⟩ := ih
      exact ⟨((Automaton.controlEquiv tm P) .accept, registers) :: trace,
        Run.cons (accept_loop_step tm eIn eOut x hn registers letter) htrace⟩

theorem reduced_universal_of_true {P : ℕ} (eIn : tm.Γ tm.k₀ ≃ Bool)
    (eOut : tm.Γ tm.k₁ ≃ Bool) (x : List Bool) (hn : x.length ≤ P)
    (hspace : ∀ t c, PSpace.run tm (x.map eIn.symm) t = some c →
      cfgSpace tm c ≤ P) {t : ℕ}
    (hhalt : PSpace.run tm (x.map eIn.symm) t =
      some (haltList tm [eOut.symm true])) :
    Universal (Automaton.reducedAutomaton tm eIn eOut P x hn)
      (Automaton.constants tm) 0 := by
  intro word
  cases word with
  | nil =>
      refine ⟨[], ((Automaton.controlEquiv tm P) .start, fun _ => 0), Run.nil _, ?_⟩
      simp [Automaton.reducedAutomaton]
  | cons first rest =>
      have hfirst : first = ((0 : Fin 1), first.2) := by
        apply Prod.ext
        · exact Fin.eq_zero _
        · rfl
      let startCfg : Configuration ℤ (Automaton.Q tm P) (Automaton.R tm P) :=
        ((Automaton.controlEquiv tm P)
          (.sim (some tm.main) tm.initialState
            (Automaton.initialHeight tm P x.length hn)),
          initialRegisters tm eIn P x)
      have hstart : Step (Automaton.reducedAutomaton tm eIn eOut P x hn)
          (Automaton.constants tm)
          ((Automaton.reducedAutomaton tm eIn eOut P x hn).initial, fun _ => 0)
          first startCfg := by
        rw [hfirst]
        exact start_step tm eIn eOut P x hn first.2 (fun _ => 0)
      by_cases hshort : rest.length ≤ t
      · obtain ⟨c, hrun⟩ := run_some_of_le tm (x.map eIn.symm) hhalt hshort
        obtain ⟨hb, registers, trace, henc, htrace⟩ :=
          simulation_prefix tm eIn eOut x hn hspace hrun rest rfl
        refine ⟨startCfg :: trace,
          ((Automaton.controlEquiv tm P) (.sim c.l c.var (heightOf tm hb)), registers),
          Run.cons hstart htrace, ?_⟩
        simp [Automaton.reducedAutomaton]
      · have htlen : t < rest.length := by omega
        let prefixWord := rest.take t
        have hprefixLen : prefixWord.length = t := by
          change (rest.take t).length = t
          simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt htlen)]
        obtain ⟨hb, registers, trace, henc, htrace⟩ :=
          simulation_prefix tm eIn eOut x hn hspace hhalt prefixWord hprefixLen
        have hdrop : rest.drop t ≠ [] := by
          intro hempty
          have := congrArg List.length hempty
          simp [List.length_drop] at this
          omega
        cases htail : rest.drop t with
        | nil => exact (hdrop htail).elim
        | cons haltLetter suffix =>
            have hrest : rest = prefixWord ++ haltLetter :: suffix := by
              change rest = rest.take t ++ haltLetter :: suffix
              rw [← htail]
              exact (List.take_append_drop t rest).symm
            have hhaltLetter : haltLetter = ((0 : Fin 1), haltLetter.2) := by
              apply Prod.ext
              · exact Fin.eq_zero _
              · rfl
            have hhaltStep : Step (Automaton.reducedAutomaton tm eIn eOut P x hn)
                (Automaton.constants tm)
                ((Automaton.controlEquiv tm P)
                  (.sim none (haltList tm [eOut.symm true]).var (heightOf tm hb)), registers)
                haltLetter ((Automaton.controlEquiv tm P) .accept, registers) := by
              rw [hhaltLetter]
              exact halted_accept_step tm eIn eOut x hn hb registers henc haltLetter.2
            obtain ⟨loopTrace, hloop⟩ :=
              accept_loop_run tm eIn eOut x hn registers suffix
            have hprefAccept := Run.snoc htrace hhaltStep
            have hrestRun := Run.append hprefAccept hloop
            have hrest' : prefixWord ++ [haltLetter] ++ suffix = rest := by
              rw [List.append_assoc]
              exact hrest.symm
            rw [hrest'] at hrestRun
            refine ⟨startCfg :: (trace ++
                [((Automaton.controlEquiv tm P) .accept, registers)] ++ loopTrace),
              ((Automaton.controlEquiv tm P) .accept, registers),
              Run.cons hstart hrestRun, ?_⟩
            simp [Automaton.reducedAutomaton]

theorem reduced_not_universal_of_false {P : ℕ} (eIn : tm.Γ tm.k₀ ≃ Bool)
    (eOut : tm.Γ tm.k₁ ≃ Bool) (x : List Bool) (hn : x.length ≤ P)
    (hspace : ∀ t c, PSpace.run tm (x.map eIn.symm) t = some c →
      cfgSpace tm c ≤ P) {t : ℕ}
    (hhalt : PSpace.run tm (x.map eIn.symm) t =
      some (haltList tm [eOut.symm false])) :
    ¬ Universal (Automaton.reducedAutomaton tm eIn eOut P x hn)
      (Automaton.constants tm) 0 := by
  intro huniversal
  let letter : Letter ℤ 1 := (0, 0)
  let prefixWord := List.replicate t letter
  let badWord := letter :: (prefixWord ++ [letter])
  obtain ⟨hb, registers, trace, henc, htrace⟩ :=
    simulation_prefix tm eIn eOut x hn hspace hhalt prefixWord (by simp [prefixWord])
  let startCfg : Configuration ℤ (Automaton.Q tm P) (Automaton.R tm P) :=
    ((Automaton.controlEquiv tm P)
      (.sim (some tm.main) tm.initialState (Automaton.initialHeight tm P x.length hn)),
      initialRegisters tm eIn P x)
  have hstart : Step (Automaton.reducedAutomaton tm eIn eOut P x hn)
      (Automaton.constants tm)
      ((Automaton.reducedAutomaton tm eIn eOut P x hn).initial, fun _ => 0)
      letter startCfg := by
    exact start_step tm eIn eOut P x hn 0 (fun _ => 0)
  have hreject : Step (Automaton.reducedAutomaton tm eIn eOut P x hn)
      (Automaton.constants tm)
      ((Automaton.controlEquiv tm P)
        (.sim none (haltList tm [eOut.symm false]).var (heightOf tm hb)), registers)
      letter ((Automaton.controlEquiv tm P) .reject, registers) := by
    exact halted_reject_step tm eIn eOut x hn hb registers henc 0
  have hcanonical : Run (Automaton.reducedAutomaton tm eIn eOut P x hn)
      (Automaton.constants tm)
      ((Automaton.reducedAutomaton tm eIn eOut P x hn).initial, fun _ => 0)
      badWord
      (startCfg :: (trace ++ [((Automaton.controlEquiv tm P) .reject, registers)]))
      ((Automaton.controlEquiv tm P) .reject, registers) := by
    exact Run.cons hstart (Run.snoc htrace hreject)
  obtain ⟨acceptTrace, acceptLast, hacceptRun, hfinal⟩ := huniversal badWord
  have hlast := (run_unique_of_step_unique
    (Automaton.reducedAutomaton tm eIn eOut P x hn) (Automaton.constants tm)
    (reducedAutomaton_step_unique tm eIn eOut P x hn) hcanonical hacceptRun).2
  rw [← hlast] at hfinal
  simp [Automaton.reducedAutomaton] at hfinal

theorem red_universal_iff (eIn : tm.Γ tm.k₀ ≃ Bool)
    (eOut : tm.Γ tm.k₁ ≃ Bool) (p : Polynomial ℕ) (yes : List Bool → Prop)
    (hdec : DecidesInSpace tm eIn eOut p (fun _ => True) yes) (x : List Bool) :
    (Automaton.red tm eIn eOut p yes hdec x).Universal ↔ yes x := by
  unfold Automaton.red IntegerInput.Universal
  dsimp only
  let P := p.eval x.length
  have hn : x.length ≤ P := Automaton.input_length_le_bound tm eIn eOut p yes hdec x
  obtain ⟨b, hbyes, hout⟩ := (hdec x trivial).1
  obtain ⟨t, hhalt, -⟩ :=
    PSpace.run_of_outputs tm (x.map eIn.symm) [eOut.symm b] hout.some
  have hspace : ∀ t c, PSpace.run tm (x.map eIn.symm) t = some c →
      cfgSpace tm c ≤ P := (hdec x trivial).2
  constructor
  · intro huniversal
    by_cases hb : b = true
    · exact hbyes.mp hb
    · have hbfalse : b = false := Bool.eq_false_of_not_eq_true hb
      subst b
      exact (reduced_not_universal_of_false tm eIn eOut x hn hspace hhalt huniversal).elim
  · intro hy
    have hb : b = true := hbyes.mpr hy
    subst b
    exact reduced_universal_of_true tm eIn eOut x hn hspace hhalt

end

end RegisterAutomata.PSpace.Hard.Correct
