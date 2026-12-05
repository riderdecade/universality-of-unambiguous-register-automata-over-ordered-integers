import RegisterAutomata.LinearAlgebra.OrderedAtoms
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace RegisterAutomata.OrderedAtoms
open scoped BigOperators

/-- Disjoint ordered pairs a_i < b_i < a_j for i < j. -/
structure CogFrame (n : Nat) where
  low : Fin n → Rat
  high : Fin n → Rat
  low_lt_high : ∀ i, low i < high i
  separated : ∀ i j, i < j → high i < low j

def CogFrame.pick {n : Nat} (F : CogFrame n) (bits : Fin n → Bool) : Tuple n :=
  ⟨(fun i => if bits i then F.high i else F.low i), by
    intro i j hij
    have hs := F.separated i j hij
    have hi := F.low_lt_high i
    have hj := F.low_lt_high j
    dsimp only
    split_ifs <;> linarith⟩

def flip {n : Nat} (i : Fin n) (bits : Fin n → Bool) : Fin n → Bool :=
  Function.update bits i (!(bits i))

theorem flip_flip {n : Nat} (i : Fin n) (bits : Fin n → Bool) :
    flip i (flip i bits) = bits := by
  funext j
  by_cases h : j = i
  · subst j; simp [flip]
  · simp [flip, Function.update_of_ne h]

theorem flip_ne {n : Nat} (i : Fin n) (bits : Fin n → Bool) :
    flip i bits ≠ bits := by
  intro h
  have he := congrFun h i
  cases hbi : bits i <;> simp [flip, hbi] at he

variable {K : Type*} [Field K]

def cubeSign {n : Nat} (bits : Fin n → Bool) : K :=
  ∏ i, if bits i then (-1 : K) else 1

theorem cubeSign_flip {n : Nat} (i : Fin n) (bits : Fin n → Bool) :
    cubeSign (K := K) (flip i bits) = - cubeSign bits := by
  classical
  unfold cubeSign
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j => if flip i bits j then (-1 : K) else 1) (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j => if bits j then (-1 : K) else 1) (Finset.mem_univ i)]
  have hp :
      (∏ j ∈ Finset.univ.erase i, if flip i bits j then (-1 : K) else 1) =
      ∏ j ∈ Finset.univ.erase i, if bits j then (-1 : K) else 1 := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [flip, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hp]
  cases hbi : bits i <;> simp [flip, hbi]

noncomputable def cog {n : Nat} (F : CogFrame n) : Vector K n :=
  ∑ bits : Fin n → Bool, Finsupp.single (F.pick bits) (cubeSign bits)

theorem erase_pick_flip {n : Nat} (F : CogFrame (n + 1))
    (i : Fin (n + 1)) (bits : Fin (n + 1) → Bool) :
    erase i (F.pick (flip i bits)) = erase i (F.pick bits) := by
  apply Subtype.ext
  funext j
  simp [erase, CogFrame.pick, flip]

/-- A cog is in every deletion-map kernel, by pairing masks that differ at the
deleted coordinate. This is a finite sum identity, not an assumed property. -/
theorem eraseMap_cog {n : Nat} (F : CogFrame (n + 1)) (i : Fin (n + 1)) :
    eraseMap (K := K) i (cog F) = 0 := by
  classical
  simp only [cog, map_sum, eraseMap_single]
  apply Finset.sum_ninvolution (flip i)
  · intro bits
    rw [erase_pick_flip, cubeSign_flip, Finsupp.single_neg]
    exact add_neg_cancel _
  · intro bits _
    exact flip_ne i bits
  · intro bits
    exact Finset.mem_univ _
  · exact flip_flip i

theorem cog_balanced {n : Nat} (F : CogFrame (n + 1)) :
    cog (K := K) F ∈ balancedSpace K n := by
  rw [mem_balancedSpace_iff]
  exact eraseMap_cog F

theorem CogFrame.pick_injective {n : Nat} (F : CogFrame n) :
    Function.Injective F.pick := by
  intro b c he
  funext i
  have hi := congrArg (fun t : Tuple n => t.val i) he
  have hlt := F.low_lt_high i
  cases hbi : b i <;> cases hci : c i <;>
    simp [CogFrame.pick, hbi, hci] at hi ⊢ <;> linarith

theorem cog_coefficient {n : Nat} (F : CogFrame n) (bits : Fin n → Bool) :
    cog (K := K) F (F.pick bits) = cubeSign bits := by
  classical
  simp only [cog, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single bits]
  · simp
  · intro b _ hne
    have hn : F.pick b ≠ F.pick bits := fun h => hne (F.pick_injective h)
    simp [hn]
  · simp

theorem cog_ne_zero {n : Nat} (F : CogFrame n) : cog (K := K) F ≠ 0 := by
  intro hz
  have hh := congrArg (fun v : Vector K n => v (F.pick (fun _ => false))) hz
  rw [cog_coefficient] at hh
  simp [cubeSign] at hh

noncomputable def cogSpan (K : Type*) [Field K] (n : Nat) :
    Submodule K (Vector K n) :=
  Submodule.span K (Set.range (cog (K := K) : CogFrame n → Vector K n))

theorem cogSpan_le_balanced (n : Nat) :
    cogSpan K (n + 1) ≤ balancedSpace K n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨F, rfl⟩
  exact cog_balanced F

def CogFrame.map {n : Nat} (F : CogFrame n) (e : Rat ≃o Rat) : CogFrame n where
  low := e ∘ F.low
  high := e ∘ F.high
  low_lt_high i := e.strictMono (F.low_lt_high i)
  separated i j hij := e.strictMono (F.separated i j hij)

theorem CogFrame.pick_map {n : Nat} (F : CogFrame n) (e : Rat ≃o Rat)
    (bits : Fin n → Bool) :
    (F.map e).pick bits = tupleEquiv e (F.pick bits) := by
  apply Subtype.ext
  funext i
  cases hi : bits i <;> simp [CogFrame.map, CogFrame.pick, tupleEquiv, hi]

theorem action_cog {n : Nat} (F : CogFrame n) (e : Rat ≃o Rat) :
    action e (cog (K := K) F) = cog (F.map e) := by
  classical
  simp only [cog, map_sum, action_single, CogFrame.pick_map]

theorem cogSpan_invariant (n : Nat) : Invariant (cogSpan K n) := by
  intro e
  have hs : cogSpan K n ≤ (cogSpan K n).comap (action e).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨F, rfl⟩
    change action e (cog F) ∈ cogSpan K n
    rw [action_cog]
    exact Submodule.subset_span ⟨F.map e, rfl⟩
  exact fun v hv => hs hv

end RegisterAutomata.OrderedAtoms
