import RegisterAutomata.Dense.DenseLiveRuns
import RegisterAutomata.LinearAlgebra.UniqueFlow
import RegisterAutomata.Dense.DenseConfigSpace

namespace RegisterAutomata.Dense

attribute [local instance] valueLT

theorem configVector_append_relations {a q k : Nat} {A : Automaton a q k 0}
    (hu : Unambiguous A) (x : Letter Rat a) (c : List (Letter Rat a) →₀ Rat)
    (hc : Finsupp.linearCombination Rat (configVector A) c = 0) :
    Finsupp.linearCombination Rat (fun w => configVector A (w ++ [x])) c = 0 := by
  let P := fun w st => Live A st ∧ Reachable A w st
  let Q := fun w st => Live A st ∧ Reachable A (w ++ [x]) st
  let R := fun p t => Step A noConstants p (mapLetter some x) t ∧ Live A t
  have hq : ∀ w t, Q w t ↔ ∃ p, P w p ∧ R p t :=
    fun w t => live_reachable_append_iff A w x t
  have huniq : ∀ w t p r, P w p → R p t → P w r → R r t → p = r := by
    intro w t p r hp hpt hr hrt
    exact reachable_predecessor_unique hu w x t hpt.2 p r hp.2 hr.2 hpt.1 hrt.1
  have hP : UniqueFlow.indicator (K := Rat) P = configVector A := by funext w st; simp [UniqueFlow.indicator, configVector, P]
  have hQ : UniqueFlow.indicator (K := Rat) Q = fun w => configVector A (w ++ [x]) := by funext w st; simp [UniqueFlow.indicator, configVector, Q]
  have hc' : Finsupp.linearCombination Rat (UniqueFlow.indicator (K := Rat) P) c = 0 := by
    rw [hP]; exact hc
  simpa only [hQ] using UniqueFlow.preserves_relations P Q R hq huniq c hc'

noncomputable def acceptanceIndicator {a q k : Nat} (A : Automaton a q k 0)
    (word : List (Letter Rat a)) : Rat := by
  classical
  exact if Accepts A word then 1 else 0

theorem acceptance_relations {a q k : Nat} {A : Automaton a q k 0}
    (hu : Unambiguous A) (c : List (Letter Rat a) →₀ Rat)
    (hc : Finsupp.linearCombination Rat (configVector A) c = 0) :
    Finsupp.linearCombination Rat (acceptanceIndicator A) c = 0 := by
  let P := fun w st => Live A st ∧ Reachable A w st
  let Q := fun w (_ : Unit) => Accepts A w
  let R := fun (st : Configuration Value q k) (_ : Unit) => A.final st.1 = true
  have hq : ∀ w y, Q w y ↔ ∃ st, P w st ∧ R st y :=
    fun w _ => accepts_iff_live_reachable_final A w
  have huniq : ∀ w y p r, P w p → R p y → P w r → R r y → p = r := by
    intro w y p r hp hpf hr hrf
    exact reachable_final_unique hu w p r hp.2 hr.2 hpf hrf
  have hP : UniqueFlow.indicator (K := Rat) P = configVector A := by funext w st; simp [UniqueFlow.indicator, configVector, P]
  have hc' : Finsupp.linearCombination Rat (UniqueFlow.indicator (K := Rat) P) c = 0 := by
    rw [hP]; exact hc
  have he := UniqueFlow.preserves_relations P Q R hq huniq c hc'
  have hp := congrFun he ()
  simpa [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    UniqueFlow.indicator, Q, acceptanceIndicator] using hp

theorem configForm_combination_val {I : Type} {q k : Nat}
    (f : I → OrderedAtoms.ConfigForm Rat q k) (c : I →₀ Rat) :
    (Finsupp.linearCombination Rat f c).val =
      Finsupp.linearCombination Rat (fun i => (f i).val) c := by
  exact Finsupp.apply_linearCombination Rat (OrderedAtoms.configForms Rat q k).subtype f c

theorem configForm_append_relations {a q k : Nat} {A : Automaton a q k 0}
    (hu : Unambiguous A) (x : Letter Rat a) (c : List (Letter Rat a) →₀ Rat)
    (hc : Finsupp.linearCombination Rat (configForm A) c = 0) :
    Finsupp.linearCombination Rat (fun w => configForm A (w ++ [x])) c = 0 := by
  have hraw : Finsupp.linearCombination Rat (configVector A) c = 0 := by
    change Finsupp.linearCombination Rat (fun w => (configForm A w).val) c = 0
    rw [← configForm_combination_val (configForm A) c, hc]
    rfl
  apply Subtype.ext
  rw [configForm_combination_val]
  exact configVector_append_relations hu x c hraw

theorem configForm_acceptance_relations {a q k : Nat} {A : Automaton a q k 0}
    (hu : Unambiguous A) (c : List (Letter Rat a) →₀ Rat)
    (hc : Finsupp.linearCombination Rat (configForm A) c = 0) :
    Finsupp.linearCombination Rat (acceptanceIndicator A) c = 0 := by
  have hraw : Finsupp.linearCombination Rat (configVector A) c = 0 := by
    change Finsupp.linearCombination Rat (fun w => (configForm A w).val) c = 0
    rw [← configForm_combination_val (configForm A) c, hc]
    rfl
  exact acceptance_relations hu c hraw

/-- Actual automaton transitions preserve finite relations, so they extend to
linear maps on the full atom-finitely-supported configuration form space. -/
theorem exists_steps {a q k : Nat} {A : Automaton a q k 0} (hu : Unambiguous A) :
    ∃ step : Letter Rat a → OrderedAtoms.ConfigForm Rat q k →ₗ[Rat]
        OrderedAtoms.ConfigForm Rat q k,
      ∀ w x, configForm A (w ++ [x]) = step x (configForm A w) := by
  exact LinearRelations.exists_word_steps (configForm A) (configForm_append_relations hu)

/-- The accepting-state output is linear on the actual generated vectors,
because an unambiguous word has at most one reachable final configuration. -/
theorem exists_output {a q k : Nat} {A : Automaton a q k 0} (hu : Unambiguous A) :
    ∃ out : OrderedAtoms.ConfigForm Rat q k →ₗ[Rat] Rat,
      ∀ w, out (configForm A w) = acceptanceIndicator A w := by
  exact LinearRelations.exists_linearMap (configForm A) (acceptanceIndicator A)
    (configForm_acceptance_relations hu)

end RegisterAutomata.Dense
