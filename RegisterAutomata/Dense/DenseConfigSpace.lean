import RegisterAutomata.LinearAlgebra.ConfigForms
import RegisterAutomata.Dense.DenseLiveRuns

namespace RegisterAutomata.InvariantChain

/-- Mapping input letters preserves length, so covariant word generators
span an invariant subspace at every length bound. The index type may be infinite. -/
theorem wordSpace_stable_of_covariant
    {K V Sigma G : Type*} [Field K] [AddCommGroup V] [Module K V]
    (act : G → V →ₗ[K] V) (letters : G → Sigma → Sigma)
    (cfg : List Sigma → V)
    (hcov : ∀ g w, act g (cfg w) = cfg (w.map (letters g))) (n : Nat) :
    InvariantActions.Stable act (wordSpace (K := K) cfg n) := by
  intro g v hv
  have hle : wordSpace (K := K) cfg n ≤ (wordSpace cfg n).comap (act g) := by
    apply Submodule.span_le.mpr
    rintro f ⟨w, hw, rfl⟩
    change act g (cfg w) ∈ wordSpace (K := K) cfg n
    rw [hcov]
    exact cfg_mem_wordSpace cfg _ (by simpa only [List.length_map])
  exact hle hv

end RegisterAutomata.InvariantChain

namespace RegisterAutomata.Dense

attribute [local instance] valueLT

theorem word_map_inverse {a : Nat} (word : List (Letter Rat a)) (e : Rat ≃o Rat) :
    (word.map (mapLetter e)).map (mapLetter e.symm) = word := by
  induction word with
  | nil => rfl
  | cons x word ih =>
    simp only [List.map_cons, ih]
    exact congrArg (fun y => y :: word) (Prod.ext rfl (e.symm_apply_apply x.2))

theorem reachable_map_iff {a q k : Nat} (A : Automaton a q k 0)
    (word : List (Letter Rat a)) (st : Configuration Value q k) (e : Rat ≃o Rat) :
    Reachable A (word.map (mapLetter e)) (mapConfiguration (mapValue e) st) ↔
      Reachable A word st := by
  constructor
  · intro h
    simpa only [word_map_inverse, mapConfiguration_inverse] using reachable_map h e.symm
  · intro h
    exact reachable_map h e

/-- Full covariance, not just invariance under word-fixing automorphisms. -/
theorem configVector_map {a q k : Nat} (A : Automaton a q k 0)
    (word : List (Letter Rat a)) (st : Configuration Value q k) (e : Rat ≃o Rat) :
    configVector A (word.map (mapLetter e)) (mapConfiguration (mapValue e) st) =
      configVector A word st := by
  unfold configVector
  rw [live_map_iff, reachable_map_iff]

/-- The actual live-and-reachable configuration function, with its proved atom support. -/
noncomputable def configForm {a q k : Nat} (A : Automaton a q k 0)
    (word : List (Letter Rat a)) : OrderedAtoms.ConfigForm Rat q k :=
  ⟨configVector A word, by
    obtain ⟨S, hS⟩ := configVector_finitely_supported A word
    exact ⟨S, hS⟩⟩

theorem configForm_action {a q k : Nat} (A : Automaton a q k 0)
    (word : List (Letter Rat a)) (e : Rat ≃o Rat) :
    OrderedAtoms.configAction e (configForm A word) =
      configForm A (word.map (mapLetter e)) := by
  apply Subtype.ext
  funext st
  change configVector A word (mapConfiguration (mapValue e.symm) st) =
    configVector A (word.map (mapLetter e)) st
  have h := configVector_map A word (mapConfiguration (mapValue e.symm) st) e
  have hi := mapConfiguration_inverse e.symm st
  change mapConfiguration (mapValue e) (mapConfiguration (mapValue e.symm) st) = st at hi
  rw [hi] at h
  exact h.symm

/-- Each length-truncated span is invariant under the infinite data-atom group. -/
theorem config_wordSpace_stable {a q k : Nat} (A : Automaton a q k 0) (n : Nat) :
    InvariantActions.Stable
      (OrderedAtoms.configAction (K := Rat) (q := q) (k := k))
      (InvariantChain.wordSpace (K := Rat) (configForm A) n) := by
  exact InvariantChain.wordSpace_stable_of_covariant
    (OrderedAtoms.configAction (K := Rat) (q := q) (k := k))
    (fun e => mapLetter e) (configForm A) (fun e w => configForm_action A w e) n

/-- The first plateau exists at the explicit proved configuration bound.
No transition preservation or language equivalence is concluded by this theorem. -/
theorem config_wordSpace_plateau {a q k : Nat} (A : Automaton a q k 0) :
    ∃ n, n ≤ OrderedAtoms.configBound q k ∧
      InvariantChain.wordSpace (K := Rat) (configForm A) n =
        InvariantChain.wordSpace (K := Rat) (configForm A) (n+1) := by
  exact InvariantChain.plateau_of_chainBound
    (InvariantActions.Stable (OrderedAtoms.configAction (K := Rat) (q := q) (k := k)))
    (OrderedAtoms.configBound q k)
    (OrderedAtoms.config_invariant_chainBound (K := Rat) q k)
    (InvariantChain.wordSpace (K := Rat) (configForm A))
    (InvariantChain.wordSpace_mono (configForm A))
    (config_wordSpace_stable A)

end RegisterAutomata.Dense
