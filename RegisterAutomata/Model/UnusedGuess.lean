import RegisterAutomata.Model.IntegerInput
import RegisterAutomata.Model.PostfixGuard
import Mathlib.Tactic

/-! A semantic obstruction to unused guessed registers. Universality under
full-trace unambiguity forces a one-letter accepting guard to mention every
new register, hence the register count is bounded by explicit guard syntax.
No machine-space conclusion is assumed. -/
namespace RegisterAutomata.UnusedGuess

def termNew {k c : Nat} : Term k c → Finset (Fin k)
  | .new i => {i}
  | _ => ∅

def guardNew {k c : Nat} : Guard k c → Finset (Fin k)
  | .truth => ∅
  | .equal s t => termNew s ∪ termNew t
  | .less s t => termNew s ∪ termNew t
  | .neg g => guardNew g
  | .conj g h => guardNew g ∪ guardNew h

theorem term_eval_update {D : Type} {k c : Nat} (cs : Fin c → D)
    (input : D) (old new : Fin k → D) (t : Term k c) (i : Fin k) (v : D)
    (h : i ∉ termNew t) :
    t.eval cs input old (Function.update new i v) = t.eval cs input old new := by
  cases t <;> simp_all [termNew,Term.eval,Function.update,ne_comm]

theorem guard_eval_update {D : Type} [LT D] {k c : Nat} (cs : Fin c → D)
    (input : D) (old new : Fin k → D) (g : Guard k c) (i : Fin k) (v : D)
    (h : i ∉ guardNew g) :
    g.eval cs input old (Function.update new i v) ↔ g.eval cs input old new := by
  induction g with
  | truth => rfl
  | equal s t =>
      have hs : i ∉ termNew s := fun hm => h (Finset.mem_union_left _ hm)
      have ht : i ∉ termNew t := fun hm => h (Finset.mem_union_right _ hm)
      simp only [Guard.eval,term_eval_update cs input old new s i v hs,
        term_eval_update cs input old new t i v ht]
  | less s t =>
      have hs : i ∉ termNew s := fun hm => h (Finset.mem_union_left _ hm)
      have ht : i ∉ termNew t := fun hm => h (Finset.mem_union_right _ hm)
      simp only [Guard.eval,term_eval_update cs input old new s i v hs,
        term_eval_update cs input old new t i v ht]
  | neg g ih => exact not_congr (ih h)
  | conj g j ihg ihj =>
      exact and_congr (ihg (fun hm => h (Finset.mem_union_left _ hm)))
        (ihj (fun hm => h (Finset.mem_union_right _ hm)))

theorem accepting_step_mentions_all {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → Int) (z : Int) (hu : Unambiguous A cs z)
    (x : Letter Int a) (t : Configuration Int q k)
    (hs : Step A cs (A.initial,fun _ => z) x t) (hf : A.final t.1 = true)
    (i : Fin k) : i ∈ guardNew (A.guard A.initial x.1 t.1) := by
  by_contra hn
  let t' : Configuration Int q k := (t.1,Function.update t.2 i (t.2 i+1))
  have hs' : Step A cs (A.initial,fun _ => z) x t' :=
    (guard_eval_update cs x.2 (fun _ => z) t.2 _ i (t.2 i+1) hn).mpr hs
  have h₁ : AcceptingTrace A cs z [x] [t] := ⟨t,.cons hs (.nil t),hf⟩
  have h₂ : AcceptingTrace A cs z [x] [t'] := ⟨t',.cons hs' (.nil t'),hf⟩
  have he : t = t' := (List.cons.inj (hu [x] [t] [t'] h₁ h₂)).1
  have hv := congrArg (fun p : Configuration Int q k => p.2 i) he
  simp [t',Function.update] at hv

theorem termNew_card_le {k c : Nat} (t : Term k c) : (termNew t).card ≤ 1 := by
  cases t <;> simp [termNew]

theorem guardNew_card_le_code {k c : Nat} (slot : Term k c → Nat) (g : Guard k c) :
    (guardNew g).card ≤ 2*(PostfixGuard.compile slot g).length := by
  induction g with
  | truth => simp [guardNew,PostfixGuard.compile]
  | equal s t =>
      have h := Finset.card_union_le (termNew s) (termNew t)
      have hs := termNew_card_le s
      have ht := termNew_card_le t
      simp only [guardNew,PostfixGuard.compile,List.length_singleton]
      omega
  | less s t =>
      have h := Finset.card_union_le (termNew s) (termNew t)
      have hs := termNew_card_le s
      have ht := termNew_card_le t
      simp only [guardNew,PostfixGuard.compile,List.length_singleton]
      omega
  | neg g ih =>
      simp only [guardNew,PostfixGuard.compile,List.length_append,List.length_singleton]
      omega
  | conj g j ihg ihj =>
      have h := Finset.card_union_le (guardNew g) (guardNew j)
      simp only [guardNew,PostfixGuard.compile,List.length_append,List.length_singleton]
      omega

theorem accepting_step_register_bound {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → Int) (z : Int) (hu : Unambiguous A cs z)
    (x : Letter Int a) (t : Configuration Int q k)
    (hs : Step A cs (A.initial,fun _ => z) x t) (hf : A.final t.1 = true)
    (slot : Term k c → Nat) :
    k ≤ 2*(PostfixGuard.compile slot (A.guard A.initial x.1 t.1)).length := by
  have he : guardNew (A.guard A.initial x.1 t.1) = Finset.univ :=
    Finset.eq_univ_of_forall (accepting_step_mentions_all A cs z hu x t hs hf)
  have hb := guardNew_card_le_code slot (A.guard A.initial x.1 t.1)
  simpa only [he,Finset.card_univ,Fintype.card_fin] using hb

theorem universal_guard_register_bound (I : IntegerInput) (hu : I.Unambiguous)
    (hU : I.Universal) (slot : Term I.registerCount I.namedConstantCount → Nat) :
    ∃ p : Fin I.controlSize, I.registerCount ≤
      2*(PostfixGuard.compile slot (I.automaton.guard I.automaton.initial
        ⟨0,I.alphabet_nonempty⟩ p)).length := by
  obtain ⟨tr,t,hr,hf⟩ := hU [(⟨0,I.alphabet_nonempty⟩,(0 : Int))]
  cases hr with
  | cons hs hr =>
      cases hr
      exact ⟨_,accepting_step_register_bound I.automaton I.constants 0 hu _ _ hs hf slot⟩

end RegisterAutomata.UnusedGuess
