import RegisterAutomata.Reduction.CoreModel
import RegisterAutomata.Model.TraceTransport

namespace RegisterAutomata

def CoreIntegral {l h : Int} (x : CoreData l h) : Prop :=
  ∃ z : Int, x = coreInt l h z

def coreFloor {l h : Int} (x : CoreData l h) : Int := Int.floor x.val

@[simp] theorem coreFloor_coreInt (l h z : Int) :
    coreFloor (coreInt l h z) = z := by simp [coreFloor, coreInt]

theorem coreFloor_injective_on {l h : Int} (x y : CoreData l h)
    (hx : CoreIntegral x) (hy : CoreIntegral y) (he : coreFloor x = coreFloor y) :
    x = y := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  simpa only [coreFloor_coreInt] using congrArg (coreInt l h) he

theorem coreFloor_lt_iff_on {l h : Int} (x y : CoreData l h)
    (hx : CoreIntegral x) (hy : CoreIntegral y) :
    coreFloor x < coreFloor y ↔ x < y := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  simp only [coreFloor_coreInt, coreInt_lt_iff]

theorem core_acceptingTrace_integral {a q k c : Nat} {l h : Int}
    (hlh : l ≤ h) (hzl : l ≤ 0) (hzh : 0 ≤ h)
    (A : Automaton a q k c) (constants : Fin c → Int)
    (hc : ∀ i, l ≤ constants i ∧ constants i ≤ h)
    (hu : Unambiguous A (coreInt l h ∘ constants) (coreInt l h 0))
    {word : List (Letter (CoreData l h) a)}
    {trace : List (Configuration (CoreData l h) q k)}
    (hr : AcceptingTrace A (coreInt l h ∘ constants) (coreInt l h 0) word trace)
    (hw : ∀ x ∈ word, CoreIntegral x.2)
    (s : Configuration (CoreData l h) q k) (hs : s ∈ trace) (i : Fin k) :
    CoreIntegral (s.2 i) := by
  have ha := core_acceptingTrace_anchored hlh hzl hzh A constants hc hu hr s hs i
  rcases ha with hb | ⟨x, hx, he⟩
  · obtain ⟨z, _, _, hz⟩ := coreDomain_between (s.2 i).property hb.1 hb.2
    exact ⟨z, Subtype.ext hz⟩
  · rw [← he]
    exact hw x hx

/-- On the unambiguity promise, universality over D implies universality over
    all integers. No restriction to a finite input domain is made. -/
theorem core_universal_implies_integer {a q k c : Nat} {l h : Int}
    (hlh : l ≤ h) (hzl : l ≤ 0) (hzh : 0 ≤ h)
    (A : Automaton a q k c) (constants : Fin c → Int)
    (hc : ∀ i, l ≤ constants i ∧ constants i ≤ h)
    (hu : Unambiguous A (coreInt l h ∘ constants) (coreInt l h 0))
    (hv : Universal A (coreInt l h ∘ constants) (coreInt l h 0)) :
    Universal A constants (0 : Int) := by
  intro word
  obtain ⟨trace, hr⟩ := hv (word.map (mapLetter (coreInt l h)))
  have hw : ∀ x ∈ word.map (mapLetter (coreInt l h)), CoreIntegral x.2 := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨y.2, rfl⟩
  have ht := core_acceptingTrace_integral hlh hzl hzh A constants hc hu hr hw
  have hm := acceptingTrace_map_on hr CoreIntegral coreFloor
    coreFloor_injective_on coreFloor_lt_iff_on
    (fun j => ⟨constants j, rfl⟩) ⟨0, rfl⟩ hw ht
  have hconst : coreFloor ∘ (coreInt l h ∘ constants) = constants := by
    funext j
    exact coreFloor_coreInt l h (constants j)
  have hword : (word.map (mapLetter (coreInt l h))).map (mapLetter coreFloor) = word := by
    rw [List.map_map]
    apply (list_map_eq_self_iff _ _).mpr
    intro x _
    exact Prod.ext rfl (coreFloor_coreInt l h x.2)
  rw [hconst, coreFloor_coreInt, hword] at hm
  exact ⟨_, hm⟩

end RegisterAutomata
