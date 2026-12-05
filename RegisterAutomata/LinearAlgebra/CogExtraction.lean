import RegisterAutomata.LinearAlgebra.BalanceSpanning
import RegisterAutomata.Reduction.FiniteOrderExtension
import RegisterAutomata.Reduction.CoreOrder

namespace RegisterAutomata.OrderedAtoms
open scoped BigOperators

def CogFrame.poles {n : Nat} (F : CogFrame n) (i : Fin (2 * n)) : Rat :=
  if i.val % 2 = 0 then F.low ⟨i.val / 2, by omega⟩
  else F.high ⟨i.val / 2, by omega⟩

theorem CogFrame.poles_strictMono {n : Nat} (F : CogFrame n) :
    StrictMono F.poles := by
  intro i j hij
  have hij' : i.val < j.val := hij
  have hle : i.val / 2 ≤ j.val / 2 := Nat.div_le_div_right (Nat.le_of_lt hij')
  by_cases heq : i.val / 2 = j.val / 2
  · have hie : i.val % 2 = 0 := by omega
    have hjo : j.val % 2 ≠ 0 := by omega
    have hind : (⟨i.val / 2, by omega⟩ : Fin n) = ⟨j.val / 2, by omega⟩ :=
      Fin.ext heq
    simpa [CogFrame.poles, hie, hjo, hind] using
      F.low_lt_high (⟨j.val / 2, by omega⟩ : Fin n)
  · have hlt : (⟨i.val / 2, by omega⟩ : Fin n) < ⟨j.val / 2, by omega⟩ := by
      change i.val / 2 < j.val / 2
      omega
    have hs := F.separated _ _ hlt
    have hi := F.low_lt_high (⟨i.val / 2, by omega⟩ : Fin n)
    have hj := F.low_lt_high (⟨j.val / 2, by omega⟩ : Fin n)
    unfold CogFrame.poles
    split_ifs <;> linarith

theorem CogFrame.poles_low {n : Nat} (F : CogFrame n) (i : Fin n) :
    F.poles ⟨2 * i.val, by omega⟩ = F.low i := by
  simp [CogFrame.poles]

theorem CogFrame.poles_high {n : Nat} (F : CogFrame n) (i : Fin n) :
    F.poles ⟨2 * i.val + 1, by omega⟩ = F.high i := by
  have he : (2 * i.val + 1) / 2 = i.val := by omega
  simp [CogFrame.poles, he]

theorem cog_frames_same_orbit {n : Nat} (F G : CogFrame n) :
    ∃ e : Rat ≃o Rat, (∀ i, e (F.low i) = G.low i) ∧
      (∀ i, e (F.high i) = G.high i) := by
  obtain ⟨e, he⟩ := RegisterAutomata.rational_finite_increasing_extension
    F.poles G.poles F.poles_strictMono G.poles_strictMono
  refine ⟨e, ?_, ?_⟩
  · intro i
    simpa only [CogFrame.poles_low] using he ⟨2 * i.val, by omega⟩
  · intro i
    simpa only [CogFrame.poles_high] using he ⟨2 * i.val + 1, by omega⟩

theorem cog_eq_of_poles {n : Nat} {K : Type*} [Field K] {F G : CogFrame n}
    (hl : F.low = G.low) (hh : F.high = G.high) :
    cog (K := K) F = cog G := by
  classical
  unfold cog
  apply Finset.sum_congr rfl
  intro bits _
  have hp : F.pick bits = G.pick bits := by
    apply Subtype.ext
    funext i
    simp [CogFrame.pick, hl, hh]
  rw [hp]

theorem cog_same_orbit {n : Nat} {K : Type*} [Field K] (F G : CogFrame n) :
    ∃ e : Rat ≃o Rat, action e (cog (K := K) F) = cog G := by
  obtain ⟨e, hl, hh⟩ := cog_frames_same_orbit F G
  refine ⟨e, ?_⟩
  rw [action_cog]
  apply cog_eq_of_poles
  · exact funext hl
  · exact funext hh

theorem invariant_containing_cog_contains_span {n : Nat} {K : Type*} [Field K]
    {U : Submodule K (Vector K n)} (hU : Invariant U)
    (F : CogFrame n) (hF : cog F ∈ U) : cogSpan K n ≤ U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨G, rfl⟩
  obtain ⟨e, he⟩ := cog_same_orbit (K := K) F G
  rw [← he]
  exact hU e _ hF

/-- Fresh high poles can be chosen before every larger old ground atom. -/
theorem fresh_frame {n : Nat} (a : Tuple n) (ground : Finset Rat)
    (ha : InGround ground a) :
    ∃ F : CogFrame n, F.low = a.val ∧
      ∀ i x, x ∈ ground → a.val i < x → F.high i < x := by
  classical
  have hg (i : Fin n) : ∃ e : Rat, 0 < e ∧
      ∀ x ∈ ground.erase (a.val i), x ≤ a.val i - e ∨ a.val i + e ≤ x :=
    RegisterAutomata.finite_anchor_gap _ _ (by simp)
  choose eps heps hgap using hg
  have hr (i : Fin n) (x : Rat) (hx : x ∈ ground) (hix : a.val i < x) :
      a.val i + eps i / 2 < x := by
    have hxe : x ∈ ground.erase (a.val i) :=
      Finset.mem_erase.mpr ⟨ne_of_gt hix, hx⟩
    have h := hgap i x hxe
    have hp := heps i
    rcases h with h | h <;> linarith
  refine ⟨⟨a.val, (fun i => a.val i + eps i / 2), ?_, ?_⟩, rfl, hr⟩
  · intro i
    have hp := heps i
    linarith
  · intro i j hij
    exact hr i (a.val j) (ha j) (a.property hij)

theorem CogFrame.low_strictMono {n : Nat} (F : CogFrame n) : StrictMono F.low := by
  intro i j hij
  exact (F.low_lt_high i).trans (F.separated i j hij)

/-- Simultaneously replace selected low poles, fixing every other datum. This
is only used on a specified finite ground before extending to an automorphism. -/
noncomputable def shiftData {n : Nat} (F : CogFrame n) (bits : Fin n → Bool) (x : Rat) : Rat :=
  if h : ∃ i, F.low i = x then (F.pick bits).val (Classical.choose h) else x

theorem shiftData_low {n : Nat} (F : CogFrame n) (bits : Fin n → Bool) (i : Fin n) :
    shiftData F bits (F.low i) = (F.pick bits).val i := by
  classical
  let h : ∃ j, F.low j = F.low i := ⟨i, rfl⟩
  have he : Classical.choose h = i := F.low_strictMono.injective (Classical.choose_spec h)
  simp only [shiftData, dif_pos h]
  exact congrArg (fun j => (F.pick bits).val j) he

theorem le_shiftData {n : Nat} (F : CogFrame n) (bits : Fin n → Bool) (x : Rat) :
    x ≤ shiftData F bits x := by
  classical
  unfold shiftData
  split_ifs with h
  · have he := Classical.choose_spec h
    have hl : F.low (Classical.choose h) ≤ (F.pick bits).val (Classical.choose h) := by
      dsimp [CogFrame.pick]
      split_ifs
      · exact (F.low_lt_high _).le
      · exact le_rfl
    exact he.symm.le.trans hl
  · exact le_rfl

theorem shiftData_lt_old {n : Nat} (F : CogFrame n) (ground : Finset Rat)
    (hfresh : ∀ i x, x ∈ ground → F.low i < x → F.high i < x)
    (bits : Fin n → Bool) {x y : Rat} (hy : y ∈ ground) (hxy : x < y) :
    shiftData F bits x < y := by
  classical
  unfold shiftData
  split_ifs with h
  · have he := Classical.choose_spec h
    dsimp [CogFrame.pick]
    split_ifs
    · exact hfresh _ y hy (by simpa only [he] using hxy)
    · simpa only [he] using hxy
  · exact hxy

theorem shiftData_flip_of_ne {n : Nat} (F : CogFrame n) (i : Fin n)
    (bits : Fin n → Bool) (x : Rat) (hx : x ≠ F.low i) :
    shiftData F (flip i bits) x = shiftData F bits x := by
  classical
  unfold shiftData
  split_ifs with h
  · have hji : Classical.choose h ≠ i := by
      intro hj
      exact hx ((hj ▸ Classical.choose_spec h).symm)
    simp [CogFrame.pick, flip, Function.update_of_ne hji]
  · rfl

/-- This automorphism is constructed from the actual finite partial graph;
no global monotonicity of shiftData is required or asserted. -/
theorem shiftData_extension {n : Nat} (F : CogFrame n) (ground : Finset Rat)
    (hfresh : ∀ i x, x ∈ ground → F.low i < x → F.high i < x)
    (bits : Fin n → Bool) :
    ∃ e : Rat ≃o Rat, ∀ x ∈ ground, e x = shiftData F bits x := by
  classical
  let s : Finset (Rat × Rat) := ground.image (fun x => (x, shiftData F bits x))
  have hlt (x y : Rat) (hx : x ∈ ground) (hy : y ∈ ground) (hxy : x < y) :
      shiftData F bits x < shiftData F bits y :=
    (shiftData_lt_old F ground hfresh bits hy hxy).trans_le (le_shiftData F bits y)
  have hs : ∀ p ∈ s, ∀ q ∈ s, cmp p.1 q.1 = cmp p.2 q.2 := by
    intro p hp q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
    rcases lt_trichotomy x y with h | h | h
    · rw [(cmp_eq_lt_iff _ _).mpr h, (cmp_eq_lt_iff _ _).mpr (hlt x y hx hy h)]
    · subst y
      simp only [cmp_self_eq_eq]
    · rw [(cmp_eq_gt_iff _ _).mpr h, (cmp_eq_gt_iff _ _).mpr (hlt y x hy hx h)]
  obtain ⟨e, he⟩ := RegisterAutomata.partial_order_iso_extension (⟨s, hs⟩ : Order.PartialIso Rat Rat)
  exact ⟨e, fun x hx => he _ _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)⟩

theorem tuple_eq_of_contains {n : Nat} (a b : Tuple n)
    (h : ∀ i, ∃ j, b.val j = a.val i) : a = b := by
  classical
  let s : Finset Rat := Finset.univ.image b.val
  have hc : s.card = n := by
    simp [s, Finset.card_image_of_injective _ b.property.injective]
  have ha : a.val = s.orderEmbOfFin hc := by
    apply Finset.orderEmbOfFin_unique hc _ a.property
    intro i
    obtain ⟨j, hj⟩ := h i
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
  have hb : b.val = s.orderEmbOfFin hc := by
    apply Finset.orderEmbOfFin_unique hc _ b.property
    intro i
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact Subtype.ext (ha.trans hb.symm)

theorem exists_missing_atom {n : Nat} (a b : Tuple n) (hne : b ≠ a) :
    ∃ i, ∀ j, b.val j ≠ a.val i := by
  classical
  by_contra hn
  push Not at hn
  exact hne (tuple_eq_of_contains a b hn).symm

noncomputable def alternatingMap {n : Nat} {K : Type*} [Field K]
    (maps : (Fin n → Bool) → (Rat ≃o Rat)) : Vector K n →ₗ[K] Vector K n :=
  ∑ bits, cubeSign (K := K) bits • (action (maps bits)).toLinearMap

theorem alternatingMap_apply {n : Nat} {K : Type*} [Field K]
    (maps : (Fin n → Bool) → (Rat ≃o Rat)) (v : Vector K n) :
    alternatingMap maps v = ∑ bits, cubeSign (K := K) bits • action (maps bits) v := by
  simp [alternatingMap]

theorem alternatingMap_mem {n : Nat} {K : Type*} [Field K]
    (maps : (Fin n → Bool) → (Rat ≃o Rat))
    {U : Submodule K (Vector K n)} (hU : Invariant U) {v : Vector K n} (hv : v ∈ U) :
    alternatingMap maps v ∈ U := by
  rw [alternatingMap_apply]
  exact Submodule.sum_mem U (fun bits _ => U.smul_mem _ (hU _ v hv))

theorem alternatingMap_selected {n : Nat} {K : Type*} [Field K]
    (F : CogFrame n) (ground : Finset Rat) (a : Tuple n)
    (ha : InGround ground a) (hFlo : F.low = a.val)
    (maps : (Fin n → Bool) → (Rat ≃o Rat))
    (hmaps : ∀ bits x, x ∈ ground → maps bits x = shiftData F bits x) (c : K) :
    alternatingMap maps (Finsupp.single a c) = c • cog F := by
  classical
  have hp (bits : Fin n → Bool) : tupleEquiv (maps bits) a = F.pick bits := by
    apply Subtype.ext
    funext i
    change maps bits (a.val i) = (F.pick bits).val i
    rw [hmaps bits _ (ha i)]
    simpa only [hFlo] using shiftData_low F bits i
  rw [alternatingMap_apply]
  simp only [action_single, hp, cog, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro bits _
  simp only [Finsupp.smul_single, smul_eq_mul, mul_comm]

theorem alternatingMap_other {n : Nat} {K : Type*} [Field K]
    (F : CogFrame n) (ground : Finset Rat) (a b : Tuple n)
    (hb : InGround ground b) (hFlo : F.low = a.val) (hne : b ≠ a)
    (maps : (Fin n → Bool) → (Rat ≃o Rat))
    (hmaps : ∀ bits x, x ∈ ground → maps bits x = shiftData F bits x) (c : K) :
    alternatingMap maps (Finsupp.single b c) = 0 := by
  classical
  obtain ⟨i, hi⟩ := exists_missing_atom a b hne
  have hp (bits : Fin n → Bool) :
      tupleEquiv (maps (flip i bits)) b = tupleEquiv (maps bits) b := by
    apply Subtype.ext
    funext j
    change maps (flip i bits) (b.val j) = maps bits (b.val j)
    rw [hmaps _ _ (hb j), hmaps _ _ (hb j)]
    apply shiftData_flip_of_ne
    simpa only [hFlo] using hi j
  rw [alternatingMap_apply]
  simp only [action_single]
  apply Finset.sum_ninvolution (flip i)
  · intro bits
    rw [hp, cubeSign_flip, neg_smul]
    exact add_neg_cancel _
  · intro bits _
    exact flip_ne i bits
  · intro bits
    exact Finset.mem_univ _
  · exact flip_flip i

/-- Finite alternating projection onto one selected supported basis coefficient. -/
theorem alternatingMap_extracts {n : Nat} {K : Type*} [Field K]
    (v : Vector K n) (a : Tuple n) (hva : v a ≠ 0)
    (F : CogFrame n) (ground : Finset Rat)
    (hg : ∀ b ∈ v.support, InGround ground b) (hFlo : F.low = a.val)
    (maps : (Fin n → Bool) → (Rat ≃o Rat))
    (hmaps : ∀ bits x, x ∈ ground → maps bits x = shiftData F bits x) :
    alternatingMap maps v = v a • cog F := by
  classical
  have hvsum : v = ∑ b ∈ v.support, Finsupp.single b (v b) := (Finsupp.sum_single v).symm
  conv_lhs => rw [hvsum, map_sum]
  rw [Finset.sum_eq_single a]
  · exact alternatingMap_selected F ground a (hg a (Finsupp.mem_support_iff.mpr hva))
      hFlo maps hmaps (v a)
  · intro b hb hne
    exact alternatingMap_other F ground a b (hg b hb) hFlo hne maps hmaps (v b)
  · intro ha
    exact False.elim (ha (Finsupp.mem_support_iff.mpr hva))

/-- Every nonzero invariant free-vector subspace contains a genuine cog.
The fresh frame and all automorphisms are constructed in this proof. -/
theorem invariant_contains_cog {n : Nat} {K : Type*} [Field K]
    (U : Submodule K (Vector K n)) (hU : Invariant U) (hUn : U ≠ ⊥) :
    ∃ F : CogFrame n, cog (K := K) F ∈ U := by
  classical
  obtain ⟨v, hv, hvn⟩ : ∃ v ∈ U, v ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hUn
    apply le_antisymm ?_ bot_le
    intro v hv
    exact hn v hv
  obtain ⟨a, hva⟩ : ∃ a, v a ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hvn (Finsupp.ext hn)
  let ground : Finset Rat := v.support.biUnion (fun b => Finset.univ.image b.val)
  have hg : ∀ b ∈ v.support, InGround ground b := by
    intro b hb i
    exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have ha := hg a (Finsupp.mem_support_iff.mpr hva)
  obtain ⟨F, hFlo, hfresh⟩ := fresh_frame a ground ha
  have hfresh' : ∀ i x, x ∈ ground → F.low i < x → F.high i < x := by
    simpa only [hFlo] using hfresh
  have hm : ∀ bits : Fin n → Bool, ∃ e : Rat ≃o Rat,
      ∀ x ∈ ground, e x = shiftData F bits x :=
    fun bits => shiftData_extension F ground hfresh' bits
  choose maps hmaps using hm
  have he := alternatingMap_extracts v a hva F ground hg hFlo maps hmaps
  have hvCog : v a • cog (K := K) F ∈ U := he ▸ alternatingMap_mem maps hU hv
  refine ⟨F, ?_⟩
  have hinv := U.smul_mem ((v a)⁻¹) hvCog
  simpa only [smul_smul, inv_mul_cancel₀ hva, one_smul] using hinv

/-- The actual simple-kernel theorem used in the ordered length recurrence. -/
theorem balanced_simple (n : Nat) (K : Type*) [Field K]
    (U : Submodule K (Vector K (n + 1))) (hU : Invariant U)
    (hUb : U ≤ balancedSpace K n) :
    U = ⊥ ∨ U = balancedSpace K n := by
  by_cases hz : U = ⊥
  · exact Or.inl hz
  · right
    obtain ⟨F, hF⟩ := invariant_contains_cog U hU hz
    apply le_antisymm hUb
    rw [balanced_eq_cogSpan]
    exact invariant_containing_cog_contains_span hU F hF

end RegisterAutomata.OrderedAtoms
