import RegisterAutomata.Reduction.CoreModel

namespace RegisterAutomata

/-- Integer universality transfers to the finite-core dense-tail domain.
    This direction does not use unambiguity. -/
theorem integer_universal_implies_core_universal {a q k c : Nat} {l h : Int}
    (hlh : l <= h) (hzl : l <= 0) (hzh : 0 <= h)
    (A : Automaton a q k c) (constants : Fin c → Int)
    (hc : ∀ i, l <= constants i ∧ constants i <= h)
    (hu : Universal A constants (0 : Int)) :
    Universal A (coreInt l h ∘ constants) (coreInt l h 0) := by
  classical
  intro word
  let data : Finset Rat := (word.map (fun x => x.2.val)).toFinset
  have hd : ∀ v ∈ data, CoreDomain l h v := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact x.2.property
  obtain ⟨e, hefix, heint, hedom⟩ := finite_pattern_automorphism hlh data hd
  let E : CoreData l h ≃o CoreData l h := coreSubtypeOrderIso e hedom
  let g : CoreData l h → Int := fun v => Int.floor (e v.val)
  let p : Int → CoreData l h := fun z => E.symm (coreInt l h z)
  have hp_inj : Function.Injective p := E.symm.injective.comp (coreInt_injective l h)
  have hp_lt : ∀ x y, p x < p y ↔ x < y := by
    intro x y
    exact E.symm.lt_iff_lt.trans (coreInt_lt_iff l h x y)
  have hfix (z : Int) (hz1 : l <= z) (hz2 : z <= h) : E (coreInt l h z) = coreInt l h z := by
    apply Subtype.ext
    exact hefix z (by exact_mod_cast hz1) (by exact_mod_cast hz2)
  have hpfix (z : Int) (hz1 : l <= z) (hz2 : z <= h) : p z = coreInt l h z := by
    exact E.symm_apply_eq.mpr (hfix z hz1 hz2).symm
  have hpg : ∀ x ∈ word, p (g x.2) = x.2 := by
    intro x hx
    have hm : x.2.val ∈ data := List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
    obtain ⟨z, hz⟩ := heint x.2.val hm
    have heq : coreInt l h (g x.2) = E x.2 := by
      apply Subtype.ext
      change ((Int.floor (e x.2.val) : Int) : Rat) = e x.2.val
      rw [hz]
      simp
    change E.symm (coreInt l h (g x.2)) = x.2
    rw [heq, E.symm_apply_apply]
  obtain ⟨trace, hr⟩ := hu (word.map (mapLetter g))
  have hm := acceptingTrace_map hr p hp_inj hp_lt
  have hconst : p ∘ constants = coreInt l h ∘ constants := by
    funext i
    exact hpfix (constants i) (hc i).1 (hc i).2
  have hzero : p 0 = coreInt l h 0 := hpfix 0 hzl hzh
  have hword : (word.map (mapLetter g)).map (mapLetter p) = word := by
    rw [List.map_map]
    apply (list_map_eq_self_iff _ _).mpr
    intro x hx
    exact Prod.ext rfl (hpg x hx)
  rw [hconst, hzero, hword] at hm
  exact ⟨_, hm⟩

end RegisterAutomata
