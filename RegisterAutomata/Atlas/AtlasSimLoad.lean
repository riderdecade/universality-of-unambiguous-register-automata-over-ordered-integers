import RegisterAutomata.Atlas.AtlasSimDefs

open Turing AtlasA

namespace AtlasSim

attribute [local instance] Tm0Computes.fin Tm0Computes.deq Tm0Computes.inh Tm0Computes.inhΛ
  Tm0Computes.deqΛ

variable {g : List Bool → Bool} (T : Tm0Computes g)

theorem clamp_eq (L : ℕ) {v : ℤ} (h0 : 0 ≤ v) (h1 : v ≤ L + 1) :
    max 0 (min ((L + 1 : ℕ) : ℤ) v) = v := by
  omega

theorem ite_self_eq (t : ℤ → Fin (NG T + 1)) (h j : ℤ) : (if j = h then t h else t j) = t j := by
  split_ifs with e <;> simp [e]

/-- The initial TM0 tape contents. -/
abbrev wl (x : List Bool) : List T.Γ := T.first ++ x.map T.enc

/-- Final head position of the loader. -/
abbrev H (x : List Bool) : ℤ := 1 - ((wl T x).length : ℤ)

/-- Target content of atlas cell `j` after loading. -/
abbrev F (x : List Bool) (j : ℤ) : T.Γ := (Tape.mk₁ (wl T x)).nth (j - H T x)

def Inv (x : List Bool) (h : ℤ) (t : ℤ → Fin (NG T + 1)) : Prop :=
  ∀ j, t j = if h < j then eG T (F T x j) else 0

theorem F_nat (x : List Bool) (j : ℤ) (n : ℕ) (hn : j - H T x = n) :
    F T x j = (wl T x).getI n := by
  rw [F, mk₁_nth, hn, if_pos (by omega)]
  simp

theorem F_neg (x : List Bool) (j : ℤ) (hn : j - H T x < 0) : F T x j = default := by
  rw [F, mk₁_nth, if_neg (by omega)]

theorem inv_write (x : List Bool) {h : ℤ} {t : ℤ → Fin (NG T + 1)} (hI : Inv T x h t) {v}
    (hv : v = eG T (F T x h)) : Inv T x (h - 1) (fun j => if j = h then v else t j) := by
  intro j
  by_cases e : j = h
  · subst e; simp [hv]
  · dsimp only; rw [if_neg e, hI j]
    by_cases e2 : h < j
    · rw [if_pos e2, if_pos (by omega)]
    · rw [if_neg e2, if_neg (by omega)]

theorem op_A_ne {a : InSym} (ha : a ≠ .right) (s) : op T .A a s = stp T .A .right s .stay := by
  cases a <;> first | rfl | exact absurd rfl ha

theorem phaseA (x : List Bool) : ∀ d : ℕ, ∀ c : Cf T, (eQ T).symm c.q = .A →
    c.p = (x.length : ℤ) + 1 - d → d ≤ x.length + 1 →
    ∃ c', Steps T x c c' (d + 1) ∧ (eQ T).symm c'.q = .B ∧ c'.p = x.length ∧
      c'.head (0 : Fin 1) = c.head (0 : Fin 1) ∧ c'.tape (0 : Fin 1) = c.tape (0 : Fin 1) := by
  intro d
  induction d with
  | zero =>
    intro c hq hp _
    have hs : symbolAt x c.p = .right := by rw [hp]; simpa using symbolAt_right x
    refine ⟨_, Steps.one T x c (by rw [hq, hs]; rfl), by simp, ?_, by simp [shift], ?_⟩
    · simp only [nxt_p, shift, hp]; omega
    · funext j; simp only [nxt_tape]; exact ite_self_eq T _ _ _
  | succ d ih =>
    intro c hq hp hd
    have hs : symbolAt x c.p ≠ .right := by
      by_cases h0 : c.p ≤ 0
      · rw [symbolAt_nonpos x h0]; simp
      · obtain ⟨i, hi⟩ : ∃ i : ℕ, c.p = (i : ℤ) + 1 := ⟨(c.p - 1).toNat, by omega⟩
        rw [hi, symbolAt_bit x i (by omega)]; simp
    have h1 := Steps.one T x c (by rw [hq, op_A_ne T hs])
    obtain ⟨c', h2, h3, h4, h5, h6⟩ := ih (nxt T x c .A .right _ .stay) (by simp)
      (by simp only [nxt_p, shift, hp]; omega) (by omega)
    refine ⟨c', ?_, h3, h4, ?_, ?_⟩
    · have := h1.trans T h2; rwa [show 1 + (d + 1) = d + 1 + 1 by omega] at this
    · rw [h5]; simp [shift]
    · rw [h6]; funext j; simp only [nxt_tape]; exact ite_self_eq T _ _ _

theorem phaseB (x : List Bool) : ∀ i : ℕ, ∀ c : Cf T, (eQ T).symm c.q = .B →
    c.p = i → i ≤ x.length → c.head (0 : Fin 1) = (i : ℤ) - x.length →
    Inv T x (c.head (0 : Fin 1)) (c.tape (0 : Fin 1)) →
    ∃ c', Steps T x c c' (i + 1) ∧ (eQ T).symm c'.q = .C (Fin.last _) ∧
      c'.head (0 : Fin 1) = -(x.length : ℤ) ∧ Inv T x (-(x.length : ℤ)) (c'.tape (0 : Fin 1)) := by
  intro i
  induction i with
  | zero =>
    intro c hq hp _ hh hI
    have hs : symbolAt x c.p = .left := symbolAt_nonpos x (by omega)
    refine ⟨_, Steps.one T x c (by rw [hq, hs]; rfl), by simp, ?_, ?_⟩
    · simp [shift, hh]
    · have : (nxt T x c (.C (Fin.last _)) .stay (c.tape (0 : Fin 1) (c.head (0 : Fin 1))) .stay).tape
          (0 : Fin 1) = c.tape (0 : Fin 1) := by
        funext j; simp only [nxt_tape]; exact ite_self_eq T _ _ _
      have e : (-(x.length : ℤ)) = c.head (0 : Fin 1) := by rw [hh]; simp
      rw [this, e]; exact hI
  | succ i ih =>
    intro c hq hp hi hh hI
    have hs : symbolAt x c.p = .bit x[i] := by
      rw [hp]; push_cast; exact symbolAt_bit x i (by omega)
    have h1 := Steps.one T x c (q' := .B) (idir := .left) (w := eG T (T.enc x[i])) (mv := .left)
      (by rw [hq, hs]; rfl)
    obtain ⟨c', h2, h3, h4, h5⟩ := ih (nxt T x c .B .left (eG T (T.enc x[i])) .left) (by simp)
      (by simp only [nxt_p, shift, hp]; omega) (by omega)
      (by simp only [nxt_head, shift, hh]; push_cast; omega)
      (by
        simp only [nxt_head, shift]
        refine inv_write T x hI ?_
        congr 1
        have e : c.head (0 : Fin 1) - H T x = ((T.first.length + i : ℕ) : ℤ) := by
          simp only [hh, H, wl, List.length_append, List.length_map]; push_cast; omega
        rw [F_nat T x _ (T.first.length + i) e]
        rw [List.getI_append_right _ _ _ (by omega)]
        simp only [Nat.add_sub_cancel_left]
        rw [List.getI_eq_getElem _ (by simp; omega)]
        simp; rfl)
    refine ⟨c', ?_, h3, h4, h5⟩
    have := h1.trans T h2; rwa [show 1 + (i + 1) = i + 1 + 1 by omega] at this

theorem phaseC (x : List Bool) : ∀ i : ℕ, ∀ (hi : i ≤ T.first.length) (c : Cf T),
    (eQ T).symm c.q = .C ⟨i, by omega⟩ →
    c.head (0 : Fin 1) = -(x.length : ℤ) - T.first.length + i →
    Inv T x (c.head (0 : Fin 1)) (c.tape (0 : Fin 1)) →
    ∃ c', Steps T x c c' (i + 1) ∧ (eQ T).symm c'.q = .sim ⟨default, T.supports.1⟩ ∧
      c'.head (0 : Fin 1) = H T x ∧ ∀ j, c'.tape (0 : Fin 1) j = eG T (F T x j) := by
  intro i
  induction i with
  | zero =>
    intro hi c hq hh hI
    refine ⟨_, Steps.one T x c (q' := .sim ⟨default, T.supports.1⟩) (idir := .stay)
      (w := c.tape (0 : Fin 1) (c.head (0 : Fin 1))) (mv := .right) (by rw [hq]; simp [op]),
      by simp, ?_, ?_⟩
    · simp [shift, hh, H, wl]; omega
    · intro j
      simp only [nxt_tape]
      rw [ite_self_eq T _ _ _, hI j]
      split_ifs with e
      · rfl
      · rw [F_neg T x j (by simp only [H, wl, List.length_append, List.length_map] at hh ⊢; omega),
          eG_default]
  | succ i ih =>
    intro hi c hq hh hI
    have h1 := Steps.one T x c (q' := .C ⟨i, by omega⟩) (idir := .stay)
      (w := eG T (T.first.getI i)) (mv := .left) (by rw [hq]; simp [op])
    obtain ⟨c', h2, h3, h4, h5⟩ := ih (by omega) (nxt T x c (.C ⟨i, by omega⟩) .stay (eG T (T.first.getI i)) .left)
      (by simp) (by simp only [nxt_head, shift, hh]; push_cast; omega)
      (by
        simp only [nxt_head, shift]
        refine inv_write T x hI ?_
        congr 1
        have e : c.head (0 : Fin 1) - H T x = ((i : ℕ) : ℤ) := by
          simp only [hh, H, wl, List.length_append, List.length_map]; push_cast; omega
        rw [F_nat T x _ i e]
        rw [List.getI_append _ _ _ (by omega)])
    refine ⟨c', ?_, h3, h4, h5⟩
    have := h1.trans T h2; rwa [show 1 + (i + 1) = i + 1 + 1 by omega] at this

end AtlasSim
