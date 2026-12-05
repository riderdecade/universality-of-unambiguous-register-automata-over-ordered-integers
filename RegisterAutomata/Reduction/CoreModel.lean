import RegisterAutomata.Reduction.CoreOrder
import RegisterAutomata.Model.Symmetry
import RegisterAutomata.Model.IntegerInput

namespace RegisterAutomata

abbrev CoreData (l h : Int) := {q : Rat // CoreDomain l h q}

def coreInt (l h : Int) (z : Int) : CoreData l h :=
  ⟨(z : Rat), int_mem_coreDomain l h z⟩

theorem coreInt_injective (l h : Int) : Function.Injective (coreInt l h) := by
  intro x y he
  have hv : (x : Rat) = (y : Rat) := congrArg Subtype.val he
  exact_mod_cast hv

theorem coreInt_lt_iff (l h x y : Int) : coreInt l h x < coreInt l h y ↔ x < y := by
  change (x : Rat) < (y : Rat) ↔ x < y
  exact_mod_cast Iff.rfl (a := x < y)

def coreAnchors {a : Nat} {l h : Int} (word : List (Letter (CoreData l h) a)) :
    Set (CoreData l h) :=
  {z | ((l : Rat) ≤ z.val ∧ z.val ≤ h) ∨ ∃ x ∈ word, x.2 = z}

/-- Whole-word anchoring over the actual finite-core, dense-tail subtype.
    Future input data are included in the anchors. -/
theorem core_acceptingTrace_anchored {a q k c : Nat} {l h : Int}
    (hlh : l ≤ h) (hzl : l ≤ 0) (hzh : 0 ≤ h)
    (A : Automaton a q k c) (constants : Fin c → Int)
    (hc : ∀ i, l ≤ constants i ∧ constants i ≤ h)
    (hu : Unambiguous A (coreInt l h ∘ constants) (coreInt l h 0))
    {word : List (Letter (CoreData l h) a)}
    {trace : List (Configuration (CoreData l h) q k)}
    (hr : AcceptingTrace A (coreInt l h ∘ constants) (coreInt l h 0) word trace)
    (s : Configuration (CoreData l h) q k) (hs : s ∈ trace) (i : Fin k) :
    s.2 i ∈ coreAnchors word := by
  classical
  apply acceptingTrace_anchored_of_movable hu hr (coreAnchors word) ?_ s hs i
  intro z hn
  have hncore : ¬((l : Rat) ≤ z.val ∧ z.val ≤ h) := fun hh => hn (Or.inl hh)
  have htail : z.val < (l : Rat) ∨ (h : Rat) < z.val := by
    by_cases hh : z.val < (l : Rat)
    · exact Or.inl hh
    · exact Or.inr (lt_of_not_ge (fun hh' => hncore ⟨le_of_not_gt hh, hh'⟩))
  let data : Finset Rat := (word.map (fun x => x.2.val)).toFinset
  have hnot : z.val ∉ data := by
    intro hm
    obtain ⟨x, hx, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    exact hn (Or.inr ⟨x, hx, Subtype.ext he⟩)
  obtain ⟨e, he, hfix, hmove, hdom⟩ := dense_tail_automorphism hlh data z.val hnot htail
  let f : CoreData l h → CoreData l h := fun v => ⟨e v.val, (hdom v.val).mpr v.property⟩
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    exact Subtype.ext (e.injective (congrArg Subtype.val hxy))
  · intro x y
    exact e.lt_iff_lt
  · intro j
    apply Subtype.ext
    exact hfix (constants j) (by exact_mod_cast (hc j).1) (by exact_mod_cast (hc j).2)
  · apply Subtype.ext
    exact hfix 0 (by exact_mod_cast hzl) (by exact_mod_cast hzh)
  · intro x hx
    apply Subtype.ext
    apply he
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
  · intro hh
    exact hmove (congrArg Subtype.val hh)

end RegisterAutomata
