import RegisterAutomata.Atlas.AtlasSimLoad

open Turing AtlasA

namespace AtlasSim

attribute [local instance] Tm0Computes.fin Tm0Computes.deq Tm0Computes.inh Tm0Computes.inhΛ
  Tm0Computes.deqΛ

variable {g : List Bool → Bool} (T : Tm0Computes g)

/-- An atlas configuration simulates a TM0 configuration. -/
def Rel (c : Cf T) (a : TM0.Cfg T.Γ T.Λ) : Prop :=
  (eQ T).symm c.q = toQ T a.q ∧ a.q ∈ T.S ∧
    ∀ j, c.tape (0 : Fin 1) j = eG T (a.Tape.nth (j - c.head (0 : Fin 1)))

theorem toQ_mem {q : T.Λ} (h : q ∈ T.S) : toQ T q = .sim ⟨q, h⟩ := by
  simp [toQ, h]

theorem rel_read {c : Cf T} {a : TM0.Cfg T.Γ T.Λ} (hR : Rel T c a) :
    (eG T).symm (c.tape (0 : Fin 1) (c.head (0 : Fin 1))) = a.Tape.head := by
  rw [hR.2.2]; simp

theorem sim_step (x : List Bool) {a b : TM0.Cfg T.Γ T.Λ} (hab : b ∈ TM0.step T.M a) {c : Cf T}
    (hR : Rel T c a) : ∃ c', Steps T x c c' 1 ∧ Rel T c' b := by
  obtain ⟨q, Tp⟩ := a
  have hrd := rel_read T hR
  obtain ⟨hq, hqS, ht⟩ := hR
  simp only at hq hqS ht hrd
  rw [toQ_mem T hqS] at hq
  simp only [TM0.step] at hab
  cases hM : T.M q Tp.head with
  | none => rw [hM] at hab; simp at hab
  | some r =>
    obtain ⟨q', st⟩ := r
    have hq' : q' ∈ T.S := T.supports.2 (by rw [hM]; rfl) hqS
    rw [hM] at hab
    simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hab
    subst hab
    cases st with
    | move d =>
      refine ⟨_, Steps.one T x c (q' := toQ T q') (idir := .stay)
        (w := c.tape (0 : Fin 1) (c.head (0 : Fin 1))) (mv := dirM d)
        (by rw [hq]; simp only [op, hrd, hM]), by simp, hq', ?_⟩
      intro j
      simp only [nxt_tape, nxt_head]
      rw [ite_self_eq T _ _ _, ht j]
      cases d
      · simp only [dirM, shift, Tape.move_left_nth]; congr 2; omega
      · simp only [dirM, shift, Tape.move_right_nth]; congr 2; omega
    | write b =>
      refine ⟨_, Steps.one T x c (q' := toQ T q') (idir := .stay)
        (w := eG T b) (mv := .stay)
        (by rw [hq]; simp only [op, hrd, hM]), by simp, hq', ?_⟩
      intro j
      simp only [nxt_tape, nxt_head, shift, Tape.write_nth]
      rw [ht j]
      by_cases e : j = c.head (0 : Fin 1)
      · simp [e]
      · simp [e, sub_eq_zero]

theorem sim_reaches (x : List Bool) {a b : TM0.Cfg T.Γ T.Λ} (h : TM0.Reaches T.M a b) :
    ∀ c : Cf T, Rel T c a → ∃ c' K, Steps T x c c' K ∧ Rel T c' b := by
  induction h with
  | refl => intro c hc; exact ⟨c, 0, Steps.refl T x c, hc⟩
  | tail _ hbc ih =>
    intro c hc
    obtain ⟨c', K, h1, h2⟩ := ih c hc
    obtain ⟨c'', h3, h4⟩ := sim_step T x hbc h2
    exact ⟨c'', K + 1, h1.trans T h3, h4⟩

theorem sim_final (x : List Bool) {a : TM0.Cfg T.Γ T.Λ} (hn : TM0.step T.M a = none) {c : Cf T}
    (hR : Rel T c a) : ∃ r, ex T x 2 c = some r ∧ r.yes = T.ans (a.Tape.nth 1) := by
  obtain ⟨q, Tp⟩ := a
  have hrd := rel_read T hR
  obtain ⟨hq, hqS, ht⟩ := hR
  simp only at hq hqS ht hrd
  rw [toQ_mem T hqS] at hq
  have hM : T.M q Tp.head = none := by
    simp only [TM0.step] at hn; exact Option.map_eq_none_iff.1 hn
  have h1 := Steps.one T x c (q' := .D) (idir := .stay)
    (w := c.tape (0 : Fin 1) (c.head (0 : Fin 1))) (mv := .right)
    (by rw [hq]; simp only [op, hrd, hM])
  set c1 := nxt T x c .D .stay (c.tape (0 : Fin 1) (c.head (0 : Fin 1))) .right with hc1
  have hh : op T ((eQ T).symm c1.q) (symbolAt x c1.p) (c1.tape (0 : Fin 1) (c1.head (0 : Fin 1)))
      = .halt (T.ans (Tp.nth 1)) := by
    rw [hc1]
    simp only [nxt_q, Equiv.symm_apply_apply, nxt_head, nxt_tape, shift]
    rw [if_neg (by omega)]
    simp only [op]
    rw [ht (c.head (0 : Fin 1) + 1)]
    simp
  obtain ⟨r, hr, hy⟩ := exec_halt T x c1 hh
  exact ⟨r, (h1 1).trans hr, hy⟩

end AtlasSim
