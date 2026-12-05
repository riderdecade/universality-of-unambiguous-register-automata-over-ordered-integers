import RegisterAutomata.Dense.DenseWordCheck
import RegisterAutomata.Reduction.FiniteOrderExtension
import Mathlib.Data.Finset.Sort

namespace RegisterAutomata.Dense

attribute [local instance] valueLT

theorem accepts_map_iff {a q k : Nat} (A : Automaton a q k 0)
    (word : List (Letter Rat a)) (e : Rat ≃o Rat) :
    Accepts A (word.map (mapLetter e)) ↔ Accepts A word := by
  constructor
  · rintro ⟨trace, hr⟩
    have hm := acceptingTrace_map hr e.symm
    have hw : (word.map (mapLetter e)).map (mapLetter e.symm) = word := by
      rw [List.map_map]
      apply (list_map_eq_self_iff _ _).mpr
      intro x _
      exact Prod.ext rfl (e.symm_apply_apply x.2)
    rw [hw] at hm
    exact ⟨_, hm⟩
  · rintro ⟨trace, hr⟩
    exact ⟨_, acceptingTrace_map hr e⟩

/-- Every word of bounded length can be moved into the finite atom set
    {1,...,L}. The map is a genuine global order automorphism; no order-type
    invariance or representative coverage is assumed. -/
theorem word_representatives {a L : Nat} (word : List (Letter Rat a))
    (hlen : word.length ≤ L) :
    ∃ e : Rat ≃o Rat, ∀ x ∈ word, ∃ j : Fin L, e x.2 = (j.val + 1 : Nat) := by
  classical
  let atoms : Finset Rat := (word.map Prod.snd).toFinset
  let index := atoms.orderIsoOfFin rfl
  let source := atoms.orderEmbOfFin rfl
  let target : Fin atoms.card → Rat := fun i => (i.val + 1 : Nat)
  have htarget : StrictMono target := by
    intro i j hij
    change ((i.val + 1 : Nat) : Rat) < ((j.val + 1 : Nat) : Rat)
    exact_mod_cast Nat.add_lt_add_right hij 1
  obtain ⟨e, he⟩ := rational_finite_increasing_extension source target source.strictMono htarget
  have hcard : atoms.card ≤ word.length := by
    simpa only [atoms, List.length_map] using List.toFinset_card_le (word.map Prod.snd)
  refine ⟨e, ?_⟩
  intro x hx
  have hm : x.2 ∈ atoms := List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
  let i := index.symm ⟨x.2, hm⟩
  have hs : source i = x.2 := by
    exact congrArg Subtype.val (index.apply_symm_apply ⟨x.2, hm⟩)
  refine ⟨⟨i.val, lt_of_lt_of_le i.isLt (hcard.trans hlen)⟩, ?_⟩
  simpa only [hs, target] using he i

end RegisterAutomata.Dense
