import RegisterAutomata.Atlas.AtlasDefs
import RegisterAutomata.Atlas.Tm0Spec
import RegisterAutomata.Atlas.AtlasSimRun

open Turing

namespace AtlasSim

attribute [local instance] Tm0Computes.fin Tm0Computes.deq Tm0Computes.inh Tm0Computes.inhΛ
  Tm0Computes.deqΛ

theorem inv_init {g : List Bool → Bool} (T : Tm0Computes g) (x : List Bool) :
    Inv T x 0 (fun _ => 0) := by
  intro j
  have hH : H T x = 1 - ((wl T x).length : ℤ) := rfl
  split_ifs with h
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, j - H T x = n := ⟨(j - H T x).toNat, by omega⟩
    rw [F_nat T x j n hn, List.getI_eq_default _ (by omega), eG_default]
  · rfl

end AtlasSim

open AtlasSim in
theorem atlas_of_tm0 (g : List Bool → Bool) (T : Tm0Computes g) :
    ∃ A : AtlasA.TM, AtlasA.Deterministic A ∧ ∀ x : List Bool,
      ∃ t r, A.exec x (fun _ => false) t (AtlasA.initial A) = some r ∧ r.yes = g x := by
  letI := T.fin; letI := T.deq; letI := T.inh; letI := T.inhΛ; letI := T.deqΛ
  refine ⟨machine T, fun q a t => ⟨_, rfl⟩, fun x => ?_⟩
  obtain ⟨L, hL, hans⟩ := T.correct x
  rw [TM0.eval, Part.mem_map_iff] at hL
  obtain ⟨cf, hcf, rfl⟩ := hL
  obtain ⟨hreach, hnone⟩ := StateTransition.mem_eval.1 hcf
  set c0 : Cf T := AtlasA.initial (machine T)
  have hq0 : (eQ T).symm c0.q = .A := (eQ T).symm_apply_eq.2 (eQ_A T).symm
  obtain ⟨c1, s1, q1, p1, h1, t1⟩ := phaseA T x (x.length + 1) c0 hq0
    (by simp [c0, AtlasA.initial]) le_rfl
  obtain ⟨c2, s2, q2, h2, i2⟩ := phaseB T x x.length c1 q1 p1 le_rfl
    (by rw [h1]; simp [c0, AtlasA.initial])
    (by rw [h1, t1]; exact inv_init T x)
  obtain ⟨c3, s3, q3, h3, t3⟩ := phaseC T x T.first.length le_rfl c2 q2 (by rw [h2]; simp)
    (by rw [h2]; exact i2)
  have hd : (default : T.Λ) ∈ T.S := T.supports.1
  obtain ⟨c4, K, s4, r4⟩ := sim_reaches T x hreach c3
    ⟨by rw [q3]; simp [TM0.init, toQ, hd], T.supports.1, by
      intro j; rw [t3 j, h3]; rfl⟩
  obtain ⟨r, hr, hy⟩ := sim_final T x hnone r4
  have s := ((s1.trans T s2).trans T s3).trans T s4
  refine ⟨2 + _, r, (s 2).trans hr, ?_⟩
  rw [hy, ← hans, Tape.right₀_nth]
  rfl
