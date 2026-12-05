import RegisterAutomata.LinearAlgebra.OrderedAtoms
import RegisterAutomata.Reduction.FiniteOrderExtension

namespace RegisterAutomata.OrderedAtoms

def takeTuple {s t : Nat} (hle : s ≤ t) (a : Tuple t) : Tuple s :=
  ⟨(fun i => a.val (Fin.castLE hle i)), by
    intro i j hij
    exact a.property hij⟩

def naturalTuple (n : Nat) : Tuple n :=
  ⟨(fun i => (i.val : Rat)), by
    intro i j hij
    have h : i.val < j.val := hij
    change (i.val : Rat) < (j.val : Rat)
    exact_mod_cast h⟩

/-- Restriction to the first coordinates is a surjection on ordered tuples;
    the proof explicitly extends the required finite ordered assignment. -/
theorem takeTuple_surjective {s t : Nat} (hle : s ≤ t) :
    Function.Surjective (takeTuple hle) := by
  intro a
  obtain ⟨e, he⟩ := RegisterAutomata.rational_finite_increasing_extension
    (naturalTuple s).val a.val (naturalTuple s).property a.property
  refine ⟨tupleEquiv e (naturalTuple t), ?_⟩
  apply Subtype.ext
  funext i
  exact he i

variable {K : Type*} [Field K]

noncomputable def takeVector {s t : Nat} (hle : s ≤ t) : Vector K t →ₗ[K] Vector K s :=
  Finsupp.lmapDomain K K (takeTuple hle)

theorem takeVector_single {s t : Nat} (hle : s ≤ t) (a : Tuple t) (c : K) :
    takeVector hle (Finsupp.single a c) = Finsupp.single (takeTuple hle a) c := by
  simp [takeVector, Finsupp.lmapDomain_apply]

theorem takeVector_surjective {s t : Nat} (hle : s ≤ t) :
    Function.Surjective (takeVector (K := K) hle) :=
  Finsupp.mapDomain_surjective (takeTuple_surjective hle)

theorem takeVector_action {s t : Nat} (hle : s ≤ t) (e : Rat ≃o Rat)
    (v : Vector K t) : takeVector hle (action e v) = action e (takeVector hle v) := by
  have h : (takeVector (K := K) hle).comp (action e).toLinearMap =
      (action e).toLinearMap.comp (takeVector hle) := by
    apply Finsupp.lhom_ext'
    intro a
    ext c
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      Finsupp.lsingle_apply, action_single, takeVector_single]
    rfl
  exact LinearMap.congr_fun h v

end RegisterAutomata.OrderedAtoms
