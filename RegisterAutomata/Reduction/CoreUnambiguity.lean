import RegisterAutomata.Reduction.CoreModel
import RegisterAutomata.Model.TraceTransport

namespace RegisterAutomata

def traceValues {α : Type} [DecidableEq α] {q k : Nat}
    (trace : List (Configuration α q k)) : Finset α :=
  (trace.flatMap (fun s => List.ofFn s.2)).toFinset

theorem mem_traceValues {α : Type} [DecidableEq α] {q k : Nat}
    {trace : List (Configuration α q k)} {s : Configuration α q k}
    (hs : s ∈ trace) (i : Fin k) : s.2 i ∈ traceValues trace := by
  apply List.mem_toFinset.mpr
  apply List.mem_flatMap.mpr
  exact ⟨s, hs, List.mem_ofFn.mpr ⟨i, rfl⟩⟩

/-- Integer unambiguity transfers to the actual finite-core dense domain.
Two entire runs are transported together on their finite common carrier. -/
theorem core_unambiguous_of_integer {a q k c : Nat} {l h : Int}
    (hlh : l ≤ h) (hzl : l ≤ 0) (hzh : 0 ≤ h)
    (A : Automaton a q k c) (constants : Fin c → Int)
    (hc : ∀ i, l ≤ constants i ∧ constants i ≤ h)
    (hu : Unambiguous A constants (0 : Int)) :
    Unambiguous A (coreInt l h ∘ constants) (coreInt l h 0) := by
  classical
  intro word trace₁ trace₂ h₁ h₂
  let carrier : Finset (CoreData l h) :=
    {coreInt l h 0} ∪ (List.ofFn (coreInt l h ∘ constants)).toFinset ∪
      (word.map Prod.snd).toFinset ∪ traceValues trace₁ ∪ traceValues trace₂
  have hcS (i : Fin c) : coreInt l h (constants i) ∈ carrier := by
    simp [carrier]
  have hzS : coreInt l h 0 ∈ carrier := by simp [carrier]
  have hwS (x : Letter (CoreData l h) a) (hx : x ∈ word) : x.2 ∈ carrier := by
    have hx' : x.2 ∈ (word.map Prod.snd).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
    simp [carrier, hx']
  have ht₁S (s : Configuration (CoreData l h) q k) (hs : s ∈ trace₁) (i : Fin k) :
      s.2 i ∈ carrier := by
    have hm := mem_traceValues hs i
    simp [carrier, hm]
  have ht₂S (s : Configuration (CoreData l h) q k) (hs : s ∈ trace₂) (i : Fin k) :
      s.2 i ∈ carrier := by
    have hm := mem_traceValues hs i
    simp [carrier, hm]
  let rationalCarrier : Finset Rat := carrier.image Subtype.val
  have hdom : ∀ x ∈ rationalCarrier, CoreDomain l h x := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    exact v.property
  obtain ⟨f, hf, hfix, hint⟩ := finite_pattern_embedding hlh rationalCarrier hdom
  let g : CoreData l h → Int := fun x => ⌊f x.val⌋
  have hcast (x : CoreData l h) (hx : x ∈ carrier) : (g x : Rat) = f x.val := by
    obtain ⟨z, hz⟩ := hint x.val (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    simp [g, hz]
  have hinj : ∀ x y : CoreData l h, x ∈ carrier → y ∈ carrier → g x = g y → x = y := by
    intro x y hx hy he
    apply Subtype.ext
    apply hf.injective
    rw [←hcast x hx, ←hcast y hy, he]
  have hlt : ∀ x y : CoreData l h, x ∈ carrier → y ∈ carrier →
      (g x < g y ↔ x < y) := by
    intro x y hx hy
    have hh : ((g x : Rat) < (g y : Rat)) ↔ x.val < y.val := by
      rw [hcast x hx, hcast y hy]
      exact hf.lt_iff_lt
    exact_mod_cast hh
  have hconstants : g ∘ (coreInt l h ∘ constants) = constants := by
    funext i
    change ⌊f (constants i : Rat)⌋ = constants i
    rw [hfix _ (by exact_mod_cast (hc i).1) (by exact_mod_cast (hc i).2)]
    simp
  have hzero : g (coreInt l h 0) = 0 := by
    change ⌊f (0 : Rat)⌋ = 0
    rw [hfix _ (by exact_mod_cast hzl) (by exact_mod_cast hzh)]
    simp
  have h₁' := acceptingTrace_map_on h₁ (fun x => x ∈ carrier) g hinj hlt hcS hzS hwS ht₁S
  have h₂' := acceptingTrace_map_on h₂ (fun x => x ∈ carrier) g hinj hlt hcS hzS hwS ht₂S
  rw [hconstants, hzero] at h₁' h₂'
  have hm := hu _ _ _ h₁' h₂'
  exact trace_map_injective_on (fun x => x ∈ carrier) g hinj ht₁S ht₂S hm

end RegisterAutomata
