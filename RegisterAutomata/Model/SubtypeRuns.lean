import RegisterAutomata.Model.Lemmas
import Mathlib.Data.List.Basic

/-! Restrict actual full runs to a data subtype when every visited register
value belongs to it. The membership premise is explicit and is discharged
by whole-word anchoring in the dense-domain application. -/
namespace RegisterAutomata.SubtypeRuns

variable {D : Type} [LT D] {p : D → Prop} {a q k c : Nat}

def configuration (s : Configuration D q k) (h : ∀ i, p (s.2 i)) :
    Configuration {x // p x} q k := (s.1, fun i => ⟨s.2 i, h i⟩)

omit [LT D] in
theorem configuration_coe (s : Configuration D q k) (h : ∀ i, p (s.2 i)) :
    mapConfiguration Subtype.val (configuration s h) = s := rfl

omit [LT D] in
theorem map_configuration_injective :
    Function.Injective (mapConfiguration (Subtype.val : {x // p x} → D) (q := q) (k := k)) := by
  intro s t h
  apply Prod.ext
  · exact congrArg (fun z : Configuration D q k => z.1) h
  · funext i
    exact Subtype.ext (congrArg (fun z => z.2 i) h)

omit [LT D] in
theorem map_trace_injective :
    Function.Injective (List.map (mapConfiguration (Subtype.val : {x // p x} → D) (q := q) (k := k))) :=
  List.map_injective_iff.mpr map_configuration_injective

theorem lift_run (M : Automaton a q k c) (cs : Fin c → {x // p x})
    (s : Configuration {x // p x} q k) (w : List (Letter {x // p x} a))
    (tr : List (Configuration D q k)) (last : Configuration D q k)
    (hr : Run M (Subtype.val ∘ cs) (mapConfiguration Subtype.val s)
      (w.map (mapLetter Subtype.val)) tr last)
    (ht : ∀ t ∈ tr, ∀ i, p (t.2 i)) :
    ∃ tr' last', Run M cs s w tr' last' ∧
      tr'.map (mapConfiguration Subtype.val) = tr ∧
      mapConfiguration Subtype.val last' = last := by
  induction w generalizing s tr last with
  | nil =>
      cases hr
      exact ⟨[], s, .nil _, rfl, rfl⟩
  | cons x w ih =>
      simp only [List.map_cons] at hr
      cases hr with
      | @cons _ t _ _ _ tr hs hr =>
          let t' := configuration t (ht t (by simp))
          have he : mapConfiguration Subtype.val t' = t := rfl
          have hstep : Step M cs s x t' := by
            apply (step_map_iff M Subtype.val Subtype.val_injective
              (fun _ _ => Iff.rfl) cs s t' x).mp
            simpa only [he] using hs
          obtain ⟨tr', last', hrun, htr, hlast⟩ :=
            ih t' tr last (by simpa only [he] using hr) (fun z hz => ht z (by simp [hz]))
          refine ⟨t' :: tr', last', .cons hstep hrun, ?_, hlast⟩
          simp only [List.map_cons, he, htr]

theorem lift_accepting_trace (M : Automaton a q k c) (cs : Fin c → {x // p x})
    (init : {x // p x}) (w : List (Letter {x // p x} a))
    (tr : List (Configuration D q k))
    (hr : AcceptingTrace M (Subtype.val ∘ cs) init.val (w.map (mapLetter Subtype.val)) tr)
    (ht : ∀ t ∈ tr, ∀ i, p (t.2 i)) :
    ∃ tr', AcceptingTrace M cs init w tr' ∧
      tr'.map (mapConfiguration Subtype.val) = tr := by
  obtain ⟨last, hrun, hf⟩ := hr
  obtain ⟨tr', last', hrun', htr, hlast⟩ :=
    lift_run M cs (M.initial, fun _ => init) w tr last hrun ht
  refine ⟨tr', ⟨last', hrun', ?_⟩, htr⟩
  have hcontrol := congrArg Prod.fst hlast
  change last'.1 = last.1 at hcontrol
  simpa only [hcontrol] using hf

end RegisterAutomata.SubtypeRuns
