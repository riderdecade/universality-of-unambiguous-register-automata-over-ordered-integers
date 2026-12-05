import RegisterAutomata.LinearAlgebra.CogSpace
import Mathlib.Order.PiLex
import Mathlib.Data.Finset.Max

namespace RegisterAutomata.OrderedAtoms
open scoped BigOperators

@[reducible] noncomputable def tupleLexOrder (n : Nat) : LinearOrder (Tuple n) :=
  LinearOrder.lift' (fun a : Tuple n => toLex a.val)
    (fun _ _ h => Subtype.ext (toLex.injective h))

attribute [local instance] tupleLexOrder

noncomputable local instance tupleLT (n : Nat) : LT (Tuple n) := (tupleLexOrder n).toLT
noncomputable local instance tupleLE (n : Nat) : LE (Tuple n) := (tupleLexOrder n).toLE
noncomputable local instance tuplePreorder (n : Nat) : Preorder (Tuple n) := (tupleLexOrder n).toPreorder
noncomputable local instance tuplePartialOrder (n : Nat) : PartialOrder (Tuple n) := (tupleLexOrder n).toPartialOrder

theorem erase_eq_outside {n : Nat} {i : Fin (n + 1)} {a b : Tuple (n + 1)}
    (h : erase i a = erase i b) (j : Fin (n + 1)) (hj : j ≠ i) :
    a.val j = b.val j := by
  obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hj
  exact congrArg (fun t : Tuple n => t.val u) h

theorem erase_eq_update {n : Nat} {i : Fin (n + 1)} {a b : Tuple (n + 1)}
    (h : erase i a = erase i b) :
    b.val = Function.update a.val i (b.val i) := by
  funext j
  by_cases hj : j = i
  · subst j; simp
  · simp [Function.update_of_ne hj, erase_eq_outside h j hj]

theorem coordinate_lt_of_erase_eq {n : Nat} {i : Fin (n + 1)}
    {a b : Tuple (n + 1)} (h : erase i a = erase i b) (hlt : a < b) :
    a.val i < b.val i := by
  change toLex a.val < toLex b.val at hlt
  rw [erase_eq_update h] at hlt
  exact Pi.lt_toLex_update_self_iff.mp hlt

/-- Each nonzero coefficient of a balanced vector has another nonzero
coefficient in every coordinate-erasure fiber. -/
theorem balanced_alternative {n : Nat} {K : Type*} [Field K]
    {v : Vector K (n + 1)} (hv : v ∈ balancedSpace K n)
    {a : Tuple (n + 1)} (ha : v a ≠ 0) (i : Fin (n + 1)) :
    ∃ b ∈ v.support, b ≠ a ∧ erase i b = erase i a := by
  classical
  have hz := (mem_balancedSpace_iff v).mp hv i
  have hh := congrArg (fun w : Vector K n => w (erase i a)) hz
  have hs :
      (∑ b ∈ v.support with erase i b = erase i a, v b) = 0 := by
    simpa only [eraseMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply_eq_sum,
      Finsupp.zero_apply] using hh
  by_contra hn
  have he : ∑ b ∈ v.support with erase i b = erase i a, v b = v a := by
    apply Finset.sum_eq_single a
    · intro b hb hne
      have hbs := (Finset.mem_filter.mp hb).1
      have hbe := (Finset.mem_filter.mp hb).2
      exact False.elim (hn ⟨b, hbs, hne, hbe⟩)
    · intro ham
      exact False.elim (ham (Finset.mem_filter.mpr
        ⟨Finsupp.mem_support_iff.mpr ha, rfl⟩))
  exact ha (he.symm.trans hs)

/-- A lexicographically first nonzero coefficient supplies all high endpoints
of a genuine interleaved cog, using only atoms already present in the vector. -/
theorem frame_of_balanced_minimum {n : Nat} {K : Type*} [Field K]
    {v : Vector K (n + 1)} (hv : v ∈ balancedSpace K n)
    {a : Tuple (n + 1)} (ha : v a ≠ 0)
    (hmin : ∀ b ∈ v.support, a ≤ b) :
    ∃ F : CogFrame (n + 1), F.low = a.val ∧
      (∀ i, ∃ b ∈ v.support, F.high i = b.val i) := by
  classical
  have hb := fun i => balanced_alternative hv ha i
  choose b hbmem hbne hberase using hb
  have hlo (i : Fin (n + 1)) : a.val i < (b i).val i := by
    apply coordinate_lt_of_erase_eq (hberase i).symm
    exact lt_of_le_of_ne (hmin _ (hbmem i)) (hbne i).symm
  refine ⟨⟨a.val, (fun i => (b i).val i), hlo, ?_⟩, rfl, ?_⟩
  · intro i j hij
    have he := erase_eq_outside (hberase i) j (ne_of_gt hij)
    simpa only [he] using (b i).property hij
  · intro i
    exact ⟨b i, hbmem i, rfl⟩

def InGround {n : Nat} (ground : Finset Rat) (a : Tuple n) : Prop :=
  ∀ i, a.val i ∈ ground

noncomputable def groundTuples (ground : Finset Rat) (n : Nat) : Finset (Tuple n) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin n => ground)).subtype StrictMono

theorem mem_groundTuples {n : Nat} (ground : Finset Rat) (a : Tuple n) :
    a ∈ groundTuples ground n ↔ InGround ground a := by
  classical
  simp [groundTuples, InGround]

theorem low_le_pick {n : Nat} (F : CogFrame n) {a : Tuple n}
    (ha : F.low = a.val) (bits : Fin n → Bool) : a ≤ F.pick bits := by
  change toLex a.val ≤ toLex (F.pick bits).val
  apply Pi.toLex_monotone
  intro i
  have hlo := le_of_lt (F.low_lt_high i)
  rw [ha] at hlo
  dsimp [CogFrame.pick]
  split_ifs
  · exact hlo
  · simp only [ha]
    exact le_refl (a.val i)

theorem cog_support_selected {n : Nat} {K : Type*} [Field K]
    (F : CogFrame n) {a : Tuple n} (ha : a ∈ (cog (K := K) F).support) :
    ∃ bits, F.pick bits = a := by
  classical
  by_contra hn
  have hz : cog (K := K) F a = 0 := by
    simp only [cog, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro bits _
    have he : F.pick bits ≠ a := fun h => hn ⟨bits, h⟩
    simp [he]
  exact (Finsupp.mem_support_iff.mp ha) hz

/-- An upper tail is only relative to a fixed finite set of ground atoms.
There is no claim that the rational lexicographic order is well founded. -/
def GroundUpper {n : Nat} (ground : Finset Rat) (S : Finset (Tuple n)) : Prop :=
  (∀ a ∈ S, InGround ground a) ∧
  ∀ a ∈ S, ∀ b, InGround ground b → a ≤ b → b ∈ S

theorem balanced_mem_cogSpan_of_groundUpper {n : Nat} {K : Type*} [Field K]
    (ground : Finset Rat) (S : Finset (Tuple (n + 1)))
    (hS : GroundUpper ground S) (v : Vector K (n + 1))
    (hvS : v.support ⊆ S) (hv : v ∈ balancedSpace K n) :
    v ∈ cogSpan K (n + 1) := by
  classical
  induction S using Finset.strongInduction generalizing v with
  | H S ih =>
    by_cases hempty : S = ∅
    · have hz : v = 0 := by
        apply Finsupp.ext
        intro a
        by_contra hn
        have hm := hvS (Finsupp.mem_support_iff.mpr hn)
        simp [hempty] at hm
      rw [hz]
      exact (cogSpan K (n + 1)).zero_mem
    have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    let a := S.min' hne
    have haS : a ∈ S := Finset.min'_mem S hne
    have hamin : ∀ b ∈ S, a ≤ b := fun b hb => Finset.min'_le S b hb
    have hu : GroundUpper ground (S.erase a) := by
      constructor
      · intro b hb
        exact hS.1 b (Finset.mem_of_mem_erase hb)
      · intro b hb c hc hbc
        have hbS := Finset.mem_of_mem_erase hb
        have hcS := hS.2 b hbS c hc hbc
        refine Finset.mem_erase.mpr ⟨?_, hcS⟩
        intro he
        subst c
        have hba : b = a := le_antisymm hbc (hamin b hbS)
        exact (Finset.mem_erase.mp hb).1 hba
    have hsmall : S.erase a ⊂ S := Finset.erase_ssubset haS
    by_cases hva : v a = 0
    · apply ih _ hsmall hu v ?_ hv
      intro b hb
      refine Finset.mem_erase.mpr ⟨?_, hvS hb⟩
      intro he
      subst b
      exact (Finsupp.mem_support_iff.mp hb) hva
    obtain ⟨F, hFlo, hFhi⟩ := frame_of_balanced_minimum hv hva
      (fun b hb => hamin b (hvS hb))
    have hpickGround (bits : Fin (n + 1) → Bool) : InGround ground (F.pick bits) := by
      intro i
      obtain ⟨b, hb, hbi⟩ := hFhi i
      have hlow := hS.1 a haS i
      have hhigh := hS.1 b (hvS hb) i
      dsimp [CogFrame.pick]
      split_ifs
      · simpa only [hbi] using hhigh
      · simpa only [hFlo] using hlow
    have hcS : (cog (K := K) F).support ⊆ S := by
      intro b hb
      obtain ⟨bits, rfl⟩ := cog_support_selected F hb
      exact hS.2 a haS _ (hpickGround bits) (low_le_pick F hFlo bits)
    have hpick : F.pick (fun _ => false) = a := by
      apply Subtype.ext
      simpa [CogFrame.pick] using hFlo
    have hcoeff : cog (K := K) F a = 1 := by
      rw [← hpick, cog_coefficient]
      simp [cubeSign]
    let w : Vector K (n + 1) := v - v a • cog F
    have hwa : w a = 0 := by simp [w, hcoeff]
    have hwS : w.support ⊆ S.erase a := by
      intro b hb
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro he
        subst b
        exact (Finsupp.mem_support_iff.mp hb) hwa
      · by_contra hbS
        have hvb : v b = 0 := by
          by_contra hn
          exact hbS (hvS (Finsupp.mem_support_iff.mpr hn))
        have hcb : cog (K := K) F b = 0 := by
          by_contra hn
          exact hbS (hcS (Finsupp.mem_support_iff.mpr hn))
        exact (Finsupp.mem_support_iff.mp hb) (by simp [w, hvb, hcb])
    have hwb : w ∈ balancedSpace K n :=
      (balancedSpace K n).sub_mem hv ((balancedSpace K n).smul_mem _ (cog_balanced F))
    have hwc := ih _ hsmall hu w hwS hwb
    have hcc : v a • cog (K := K) F ∈ cogSpan K (n + 1) :=
      (cogSpan K (n + 1)).smul_mem _ (Submodule.subset_span ⟨F, rfl⟩)
    have heq : v = w + v a • cog F := by dsimp [w]; abel
    rw [heq]
    exact (cogSpan K (n + 1)).add_mem hwc hcc

/-- Every balanced finitely supported vector is spanned by actual cogs.
Termination is induction on a finite upper tail over the original ground atoms. -/
theorem balanced_le_cogSpan (n : Nat) (K : Type*) [Field K] :
    balancedSpace K n ≤ cogSpan K (n + 1) := by
  classical
  intro v hv
  let ground : Finset Rat := v.support.biUnion (fun a => Finset.univ.image a.val)
  have hground : ∀ a ∈ v.support, InGround ground a := by
    intro a ha i
    exact Finset.mem_biUnion.mpr
      ⟨a, ha, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  apply balanced_mem_cogSpan_of_groundUpper ground (groundTuples ground (n + 1)) ?_ v ?_ hv
  · constructor
    · intro a ha
      exact (mem_groundTuples ground a).mp ha
    · intro a ha b hb _
      exact (mem_groundTuples ground b).mpr hb
  · intro a ha
    exact (mem_groundTuples ground a).mpr (hground a ha)

theorem balanced_eq_cogSpan (n : Nat) (K : Type*) [Field K] :
    balancedSpace K n = cogSpan K (n + 1) :=
  le_antisymm (balanced_le_cogSpan n K) (cogSpan_le_balanced n)

end RegisterAutomata.OrderedAtoms
