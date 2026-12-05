import RegisterAutomata.PSpace.Hardness.Encoder

/-!
The encoder's output is exactly the binary encoding of the reduced
automaton.
-/

namespace RegisterAutomata.PSpace.Hard.Encoder

open Turing
open scoped Classical
open RegisterAutomata.PSpace.Hard.Automaton RegisterAutomata.PSpace.Hard.Numbering

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-! ### List facts -/

theorem flatMap_unique {α β : Type} (l : List α) (hl : l.Nodup) (x0 : α)
    (h0 : x0 ∈ l) (q : α → Prop) [DecidablePred q] (hq : ∀ x ∈ l, q x ↔ x = x0)
    (f : α → List β) : (l.flatMap fun x => if q x then f x else []) = f x0 := by
  induction l with
  | nil => simp at h0
  | cons a l ih =>
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons]
      by_cases ha : a = x0
      · have hqa : q a := (hq a (by simp)).2 ha
        have rest : (l.flatMap fun x => if q x then f x else []) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro x hx
          have : ¬q x := fun h => by
            have := (hq x (by simp [hx])).1 h
            exact hl.1 (ha ▸ this ▸ hx)
          rw [if_neg this]
        rw [if_pos hqa, rest, List.append_nil, ha]
      · have hqa : ¬q a := fun h => ha ((hq a (by simp)).1 h)
        rw [if_neg hqa, List.nil_append]
        exact ih hl.2 (by
          rcases List.mem_cons.1 h0 with h | h
          · exact absurd h.symm ha
          · exact h) fun x hx => hq x (by simp [hx])

theorem finRange_map_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

theorem flatMap_finRange {β : Type} (n : ℕ) (g : Fin n → List β) (f : ℕ → List β)
    (h : ∀ i : Fin n, g i = f i.val) :
    (List.finRange n).flatMap g = (List.range n).flatMap f := by
  rw [← finRange_map_val, List.flatMap_map]
  exact List.flatMap_congr fun i _ => h i

theorem flatMap_ofFn {α β : Type} (n : ℕ) (g : Fin n → α) (h : α → List β)
    (f : ℕ → List β) (e : ∀ i : Fin n, h (g i) = f i.val) :
    (List.ofFn g).flatMap h = (List.range n).flatMap f := by
  rw [List.ofFn_eq_map, List.flatMap_map]
  exact flatMap_finRange n _ f e

/-! ### Guard pieces -/

variable {k c : ℕ}

theorem ins_atom (a b : ℕ) : insBits [(1, a, b)] = atomB a b := by
  simp only [insBits, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

theorem ins_false : insBits (code (falseGuard : Guard k c)) = falseB := rfl

theorem ins_conj (g h : Guard k c) :
    insBits (code (.conj g h)) =
      insBits (code g) ++ insBits (code h) ++ insBits [(4, 0, 0)] := by
  rw [code_conj, insBits_append, insBits_append]

theorem ins_neg (g : Guard k c) :
    insBits (code (.neg g)) = insBits (code g) ++ insBits [(3, 0, 0)] := by
  rw [code_neg, insBits_append]

theorem ins_all_ofFn {n : ℕ} (g : Fin n → Guard k c) (f : ℕ → List Bool)
    (h : ∀ i : Fin n, insBits (code (g i)) = f i.val) :
    insBits (code (all (List.ofFn g))) = (List.range n).flatMap f ++ tailB n := by
  set F : ℕ → List I := fun i => if hi : i < n then code (g ⟨i, hi⟩) else [] with hF
  have e : ∀ i : Fin n, code (g i) = F i.val := fun i => by simp [hF, i.isLt]
  rw [insBits_all_ofFn g F e, tailB, List.append_assoc]
  congr 1
  refine List.flatMap_congr fun i hi => ?_
  have hi' : i < n := List.mem_range.1 hi
  rw [← h ⟨i, hi'⟩, e ⟨i, hi'⟩]

theorem ins_any (gs : List (Guard k c)) :
    insBits (code (any gs)) =
      (gs.flatMap fun g => insBits (code g) ++ insBits [(3, 0, 0)]) ++
        (insBits [(0, 0, 0)] ++ (gs.flatMap fun _ => insBits [(4, 0, 0)]) ++
          insBits [(3, 0, 0)]) := by
  have rep : ∀ m : ℕ, ∀ l : List (Guard k c), l.length = m →
      insBits (List.replicate m (4, 0, 0)) = l.flatMap fun _ => insBits [(4, 0, 0)] := by
    intro m l
    induction l generalizing m with
    | nil =>
        intro h
        subst h
        rfl
    | cons a l ih =>
        intro h
        subst h
        rw [List.length_cons, List.replicate_succ, ← List.singleton_append,
          insBits_append, ih _ rfl, List.flatMap_cons]
  rw [code_any]
  simp only [anyCode, allCode, insBits_append, insBits_flatten, List.map_map,
    List.flatMap_map, List.length_map, Function.comp_def, List.append_assoc]
  rw [rep _ gs rfl]

variable (tm : FinTM2) [∀ k, Fintype (tm.Γ k)]
variable (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool) (p : Polynomial ℕ)
variable (x : List Bool)

theorem registerEquiv_symm_val (i : Fin (K tm)) (j : Fin (Pv p x)) :
    (registerEquiv tm (Pv p x) ⟨stack tm i, j⟩).val = j.val + Pv p x * i.val := by
  change j.val + Pv p x * (kEquiv tm (stack tm i)).val = _
  rw [stack, Equiv.apply_symm_apply]

theorem ins_regs (g : Fin (Automaton.R tm (Pv p x)) → Guard k c)
    (f : Fin (K tm) → ℕ → List Bool)
    (h : ∀ (i : Fin (K tm)) (j : Fin (Pv p x)),
      insBits (code (g (registerEquiv tm (Pv p x) ⟨stack tm i, j⟩))) = f i j.val) :
    insBits (code (all (List.ofFn g))) = regB tm p x f := by
  set F : ℕ → List Bool := fun n =>
    if hn : n < Automaton.R tm (Pv p x) then insBits (code (g ⟨n, hn⟩)) else [] with hF
  rw [ins_all_ofFn g F fun i => by simp [hF, i.isLt]]
  unfold regB
  congr 1
  change (List.range (K tm * Pv p x)).flatMap F = _
  rw [range_mul, List.flatMap_assoc]
  symm
  refine flatMap_finRange (K tm) _ _ fun i => ?_
  rw [List.flatMap_map]
  refine List.flatMap_congr fun j hj => ?_
  have hj' : j < Pv p x := List.mem_range.1 hj
  have e := registerEquiv_symm_val tm p x i ⟨j, hj'⟩
  have hlt : j + Pv p x * i.val < Automaton.R tm (Pv p x) := by
    rw [← e]
    exact (registerEquiv tm (Pv p x) ⟨stack tm i, ⟨j, hj'⟩⟩).isLt
  have hr : (⟨j + Pv p x * i.val, hlt⟩ : Fin (Automaton.R tm (Pv p x))) =
      registerEquiv tm (Pv p x) ⟨stack tm i, ⟨j, hj'⟩⟩ := Fin.ext e.symm
  simp only [hF, dif_pos hlt, hr]
  exact (h i ⟨j, hj'⟩).symm

theorem ins_keep (i : Fin (K tm)) (j : Fin (Pv p x)) (c : ℕ) :
    insBits (code (keepRegister (c := c)
      (registerIndex tm (stack tm i) j))) = keepB tm p x i j.val := by
  have e : (registerIndex tm (stack tm i) j).val = j.val + Pv p x * i.val :=
    registerEquiv_symm_val tm p x i j
  change insBits [(1, 1 + Automaton.R tm (Pv p x) + _, 1 + _)] = _
  rw [ins_atom, e]
  rfl

theorem ins_set (i : Fin (K tm)) (j : Fin (Pv p x))
    (z : Fin (Automaton.G tm)) :
    insBits (code (setRegister (registerIndex tm (stack tm i) j) z)) =
      setB tm p x i j.val z.val := by
  have e : (registerIndex tm (stack tm i) j).val = j.val + Pv p x * i.val :=
    registerEquiv_symm_val tm p x i j
  change insBits [(1, 1 + Automaton.R tm (Pv p x) + _,
    1 + Automaton.R tm (Pv p x) + Automaton.R tm (Pv p x) + _)] = _
  rw [ins_atom, e]
  rfl

theorem ins_keepAll (c : ℕ) :
    insBits (code (keepAll : Guard (Automaton.R tm (Pv p x)) c)) =
      keepAllB tm p x := by
  refine ins_regs tm p x _ _ fun i j => ?_
  exact ins_keep tm p x i j c

theorem ins_start :
    insBits (code (startGuard tm eIn (Pv p x) x)) =
      regB tm p x (startB tm eIn p x) := by
  refine ins_regs tm p x _ _ fun i j => ?_
  simp only [Equiv.symm_apply_apply]
  refine (ins_set tm p x i j _).trans ?_
  unfold startB inputRegisterValue
  have hk : stack tm i = tm.k₀ ↔ i = kEquiv tm tm.k₀ := by
    rw [stack, Equiv.symm_apply_eq]
  by_cases h : i = kEquiv tm tm.k₀
  · have h' : stack tm i = tm.k₀ := hk.2 h
    simp only [dif_pos h', if_pos h]
    by_cases hj : j.val < x.length
    · simp only [dif_pos hj, if_pos hj]
      have hl : x.length - 1 - j.val < x.length := by omega
      have eg : x.get ⟨x.length - 1 - j.val, hl⟩ = x.getD (x.length - 1 - j.val) false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
      rw [eg]
      cases x.getD (x.length - 1 - j.val) false <;> rfl
    · simp only [dif_neg hj, if_neg hj]
      rfl
  · have h' : ¬stack tm i = tm.k₀ := fun e => h (hk.1 e)
    simp only [dif_neg h', if_neg h]
    rfl

/-! ### Simulation guards -/

variable {P : ℕ}

/-- The numbered control's digits agree with the heights `h`. -/
def Digits (s : ℕ) (h : ∀ _k : tm.K, Fin (Pv p x + 1)) : Prop :=
  ∀ i : Fin (K tm), dig tm p x s i.val = (h (stack tm i)).val

theorem ins_updated (s : ℕ) (h : ∀ _k : tm.K, Fin (Pv p x + 1))
    (hd : Digits tm p x s h) (e : Window.Effect tm.Γ) :
    insBits (code (updatedRegisterGuard tm h e)) =
      regB tm p x (updB tm p x s e) := by
  refine ins_regs tm p x _ _ fun i j => ?_
  simp only [Equiv.symm_apply_apply]
  unfold updatedRegisterAtom updB
  simp only [hd i]
  by_cases h1 : j.val < (h (stack tm i)).val - e.pops (stack tm i)
  · simp only [dif_pos h1, if_pos h1]
    exact ins_keep tm p x i j _
  · simp only [dif_neg h1, if_neg h1]
    by_cases h2 : j.val - ((h (stack tm i)).val - e.pops (stack tm i)) <
        (e.pushed (stack tm i)).length
    · simp only [dif_pos h2, if_pos h2]
      set n := j.val - ((h (stack tm i)).val - e.pops (stack tm i)) with hn
      refine (ins_set tm p x i j _).trans ?_
      symm
      refine flatMap_unique (List.finRange _) (List.nodup_finRange _) ⟨n, h2⟩
        (List.mem_finRange _) (fun r : Fin (e.pushed (stack tm i)).length => n = r.val)
        (fun r _ => by rw [Fin.ext_iff]; exact eq_comm) _ |>.trans ?_
      unfold pushCode
      congr 3
      exact congrArg _ (Fin.ext (by simp [Fin.val_rev]; omega))
    · simp only [dif_neg h2, if_neg h2]
      exact ins_keep tm p x i j _

theorem ins_window (s : ℕ) (h : ∀ _k : tm.K, Fin (Pv p x + 1))
    (hd : Digits tm p x s h) {D : ℕ} (w : Windows tm D h) :
    insBits (code (windowGuard tm h w)) = winB tm p x s (windowStacks tm w) := by
  unfold windowGuard winB
  rw [ins_all_ofFn _ (fun n => if hn : n < K tm then
    winRowB tm p x s (windowStacks tm w) ⟨n, hn⟩ else [])]
  · congr 1
    symm
    exact flatMap_finRange _ _ _ fun i => by simp [i.isLt]
  · intro i
    simp only [dif_pos i.isLt, Fin.eta]
    change insBits (code (windowRowGuard tm h w (stack tm i))) = _
    have hlen : (windowStacks tm w (stack tm i)).length =
        min D (h (stack tm i)).val := (w (stack tm i)).2
    unfold windowRowGuard winRowB
    set F : ℕ → List Bool := fun r =>
      if hr : r < (windowStacks tm w (stack tm i)).length then
        atomB (1 + (dig tm p x s i.val - 1 - r + Pv p x * i.val))
          (1 + Rv tm p x + Rv tm p x +
            (symbolCode tm (stack tm i)
              ((windowStacks tm w (stack tm i)).get ⟨r, hr⟩)).val)
      else [] with hF
    rw [ins_all_ofFn _ F, ← hlen]
    · congr 1
      symm
      exact flatMap_finRange _ _ _ fun r => by simp [hF]
    · intro r
      have hr : r.val < (windowStacks tm w (stack tm i)).length := by
        rw [hlen]
        exact r.isLt
      have hh := (h (stack tm i)).isLt
      have hjlt : (h (stack tm i)).val - 1 - r.val < Pv p x := by
        have := r.isLt
        omega
      have e : (registerIndex tm (stack tm i)
          (⟨(h (stack tm i)).val - 1 - r.val, hjlt⟩ : Fin (Pv p x))).val =
          (h (stack tm i)).val - 1 - r.val + Pv p x * i.val :=
        registerEquiv_symm_val tm p x i _
      simp only [hF, dif_pos hr]
      change insBits [(1, 1 + _, 1 + Automaton.R tm (Pv p x) +
        Automaton.R tm (Pv p x) + _)] = _
      rw [ins_atom, e, hd i]
      rfl

theorem newH_eq (s : ℕ) (h : ∀ _k : tm.K, Fin (Pv p x + 1))
    (hd : Digits tm p x s h) (e : Window.Effect tm.Γ) (i : Fin (K tm)) :
    newH tm p x s e i =
      (h (stack tm i)).val - e.pops (stack tm i) + (e.pushed (stack tm i)).length := by
  unfold newH
  rw [hd i]

theorem bad_iff (s : ℕ) (h : ∀ _k : tm.K, Fin (Pv p x + 1))
    (hd : Digits tm p x s h) (e : Window.Effect tm.Γ) :
    bad tm p x s e = 0 ↔
      ∀ k, (h k).val - e.pops k + (e.pushed k).length ≤ Pv p x := by
  unfold bad
  rw [List.sum_eq_zero_iff]
  constructor
  · intro H k
    have := H _ (List.mem_map.2 ⟨kEquiv tm k, List.mem_finRange _, rfl⟩)
    rw [newH_eq tm p x s h hd] at this
    have key : ∀ z : tm.K, z = k →
        (h z).val - e.pops z + (e.pushed z).length - Pv p x = 0 →
        (h k).val - e.pops k + (e.pushed k).length ≤ Pv p x := by
      intro z hz hh
      subst hz
      omega
    exact key _ (Equiv.symm_apply_apply _ _) this
  · intro H y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy
    rw [newH_eq tm p x s h hd]
    have := H (stack tm i)
    omega

theorem sum_finRange (n : ℕ) (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i, f i :=
  (Fin.sum_univ_def f).symm

theorem ins_case (s : ℕ) (t : Fin (Automaton.Q tm (Pv p x)))
    (h : ∀ _k : tm.K, Fin (Pv p x + 1)) (hd : Digits tm p x s h)
    (l : tm.Λ) (v : tm.σ) (w : Windows tm (Window.depth (tm.m l)) h) :
    insBits (code (simulationCaseGuard tm l v h
      ((controlEquiv tm (Pv p x)).symm t) w)) =
      caseB tm p x s t.val l v (windowStacks tm w) := by
  unfold simulationCaseGuard caseB summaryFor
  simp only []
  set sm := Window.summarize (tm.m l) v (windowStacks tm w) with hsm
  by_cases hok : ∀ k, (h k).val - sm.effect.pops k + (sm.effect.pushed k).length ≤ Pv p x
  · have hb : bad tm p x s sm.effect = 0 := (bad_iff tm p x s h hd _).2 hok
    rw [dif_pos hok, if_pos hb]
    have ht : (controlEquiv tm (Pv p x)).symm t =
          .sim sm.label sm.var (updatedHeight tm h sm.effect hok) ↔
        t.val = targetCode tm p x s sm := by
      rw [control_eq_iff, controlEquiv_sim]
      have : simCode tm (Pv p x) sm.label sm.var (updatedHeight tm h sm.effect hok) =
          targetCode tm p x s sm := by
        unfold simCode targetCode heightCode
        rw [sum_finRange]
        congr 2
        exact Finset.sum_congr rfl fun i _ => by
          rw [newH_eq tm p x s h hd]
          rfl
      rw [this]
    by_cases hq : t.val = targetCode tm p x s sm
    · rw [if_pos (ht.2 hq), if_pos hq, ins_conj, ins_window tm p x s h hd,
        ins_updated tm p x s h hd]
    · rw [if_neg (fun e => hq (ht.1 e)), if_neg hq]
      rfl
  · have hb : ¬bad tm p x s sm.effect = 0 := fun e =>
      hok ((bad_iff tm p x s h hd _).1 e)
    rw [dif_neg hok, if_neg hb]
    have ht : (controlEquiv tm (Pv p x)).symm t = .reject ↔ t.val = 2 := by
      rw [control_eq_iff, controlEquiv_reject]
    by_cases hq : t.val = 2
    · rw [if_pos (ht.2 hq), if_pos hq, ins_conj, ins_window tm p x s h hd,
        ins_keepAll]
    · rw [if_neg (fun e => hq (ht.1 e)), if_neg hq]
      rfl

theorem windows_toList (D : ℕ) (h : ∀ _k : tm.K, Fin (Pv p x + 1))
    (m : Fin (K tm) → Fin (D + 1))
    (hm : ∀ k : tm.K, (m (kEquiv tm k)).val = min D (h k).val) :
    (Finset.univ : Finset (Windows tm D h)).toList.map
      (fun w => windowStacks tm w) = stacksOf tm m := by
  have key : ∀ n1 n2 : tm.K → ℕ, n1 = n2 →
      (Finset.univ : Finset (∀ k, List.Vector (tm.Γ k) (n1 k))).toList.map
          (fun w k => (w k).1) =
        (Finset.univ : Finset (∀ k, List.Vector (tm.Γ k) (n2 k))).toList.map
          (fun w k => (w k).1) := by
    intro n1 n2 e
    subst e
    rfl
  unfold stacksOf
  convert key (fun k => min D (h k).val) (fun k => (m (kEquiv tm k)).val)
    (funext fun k => (hm k).symm)
  all_goals rfl

theorem ins_simulation (s : ℕ) (t : Fin (Automaton.Q tm (Pv p x)))
    (h : ∀ _k : tm.K, Fin (Pv p x + 1)) (hd : Digits tm p x s h)
    (l : tm.Λ) (v : tm.σ) :
    insBits (code (simulationGuard tm l v h ((controlEquiv tm (Pv p x)).symm t))) =
      simAllB tm p x s t.val l v := by
  set D := Window.depth (tm.m l) with hD
  set m0 : Fin (K tm) → Fin (D + 1) := fun i =>
    ⟨min D (h (stack tm i)).val, by omega⟩ with hm0
  have hmin : minCode tm p x s D = (finFunctionFinEquiv m0).val := by
    unfold minCode
    rw [sum_finRange, finFunctionFinEquiv_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hd i]
  have sel : simAllB tm p x s t.val l v = simB tm p x s t.val l v m0 := by
    unfold simAllB
    refine flatMap_unique _ (Finset.nodup_toList _) m0 (by simp)
      (fun m : Fin (K tm) → Fin (D + 1) =>
        minCode tm p x s D = (finFunctionFinEquiv m).val) (fun m _ => ?_) _
    rw [hmin, Fin.val_inj, finFunctionFinEquiv.injective.eq_iff]
    exact eq_comm
  have hw := windows_toList tm p x D h m0 fun k => by
    simp only [hm0, stack, Equiv.symm_apply_apply]
  rw [sel]
  unfold simulationGuard simB
  rw [ins_any, ← hw]
  simp only [List.flatMap_map]
  congr 1
  exact List.flatMap_congr fun w _ => by rw [ins_case tm p x s t h hd]

/-! ### Halting and the whole transition guard -/

theorem ins_haltCond (s : ℕ) (h : ∀ _k : tm.K, Fin (Pv p x + 1))
    (hd : Digits tm p x s h) :
    insBits (code (haltedCondition tm eOut h)) = haltCondB tm eOut p x s := by
  have e : dig tm p x s (kEquiv tm tm.k₁).val = (h tm.k₁).val := by
    have := hd (kEquiv tm tm.k₁)
    rwa [stack, Equiv.symm_apply_apply] at this
  unfold haltedCondition haltCondB
  rw [e]
  by_cases hh : (h tm.k₁).val = 1
  · rw [dif_pos hh, if_pos hh]
    change insBits [(1, 1 + (0 + Pv p x * (kEquiv tm tm.k₁).val),
      1 + Automaton.R tm (Pv p x) + Automaton.R tm (Pv p x) + outTrue tm eOut)] = _
    exact ins_atom _ _
  · rw [dif_neg hh, if_neg hh]
    rfl

theorem ins_halted (s : ℕ) (t : Fin (Automaton.Q tm (Pv p x)))
    (h : ∀ _k : tm.K, Fin (Pv p x + 1)) (hd : Digits tm p x s h) :
    insBits (code (haltedGuard tm eOut h ((controlEquiv tm (Pv p x)).symm t))) =
      haltedB tm eOut p x s t.val := by
  have ha : (controlEquiv tm (Pv p x)).symm t = .accept ↔ t.val = 1 := by
    rw [control_eq_iff, controlEquiv_accept]
  have hr : (controlEquiv tm (Pv p x)).symm t = .reject ↔ t.val = 2 := by
    rw [control_eq_iff, controlEquiv_reject]
  unfold haltedGuard haltedB
  by_cases h1 : t.val = 1
  · rw [if_pos (ha.2 h1), if_pos h1, ins_conj, ins_haltCond tm eOut p x s h hd,
      ins_keepAll]
  · rw [if_neg (fun e => h1 (ha.1 e)), if_neg h1]
    by_cases h2 : t.val = 2
    · rw [if_pos (hr.2 h2), if_pos h2, ins_conj, ins_neg,
        ins_haltCond tm eOut p x s h hd, ins_keepAll]
    · rw [if_neg (fun e => h2 (hr.1 e)), if_neg h2]
      rfl

theorem labelIndex_some_injective (l l' : tm.Λ)
    (h : labelIndex tm (some l) = labelIndex tm (some l')) : l = l' := by
  simp only [labelIndex, Nat.add_right_cancel_iff, Fin.val_inj] at h
  exact (labelEquiv tm).injective h

theorem ins_trans (hn : x.length ≤ Pv p x)
    (s t : Fin (Automaton.Q tm (Pv p x))) :
    insBits (code (transitionGuard tm eIn eOut (Pv p x) x hn
      ((controlEquiv tm (Pv p x)).symm s) ((controlEquiv tm (Pv p x)).symm t))) =
      transB tm eIn eOut p x s.val t.val := by
  have hsrc : ∀ c : Control tm (Pv p x),
      (controlEquiv tm (Pv p x)).symm s = c ↔
        s.val = (controlEquiv tm (Pv p x) c).val := fun c => control_eq_iff tm c s
  unfold transB
  by_cases h0 : s.val = 0
  · rw [(hsrc .start).2 h0, if_pos h0]
    simp only [transitionGuard]
    have ht : (controlEquiv tm (Pv p x)).symm t =
          .sim (some tm.main) tm.initialState (initialHeight tm (Pv p x) x.length hn) ↔
        t.val = startTarget tm p x := by
      rw [control_eq_iff, controlEquiv_sim]
      have : simCode tm (Pv p x) (some tm.main) tm.initialState
          (initialHeight tm (Pv p x) x.length hn) = startTarget tm p x := by
        unfold simCode startTarget heightCode
        rw [sum_finRange]
        congr 2
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        unfold initialHeight
        have e : (kEquiv tm).symm i = tm.k₀ ↔ i = kEquiv tm tm.k₀ :=
          Equiv.symm_apply_eq _
        by_cases hi : i = kEquiv tm tm.k₀
        · rw [if_pos (e.2 hi), if_pos hi]
        · rw [if_neg (fun q => hi (e.1 q)), if_neg hi]
          rfl
      rw [this]
    by_cases hq : t.val = startTarget tm p x
    · rw [if_pos (ht.2 hq), if_pos hq]
      exact ins_start tm eIn p x
    · rw [if_neg (fun e => hq (ht.1 e)), if_neg hq]
      rfl
  rw [if_neg h0]
  by_cases h1 : s.val = 1
  · rw [(hsrc .accept).2 h1, if_pos h1]
    simp only [transitionGuard]
    have ht : (controlEquiv tm (Pv p x)).symm t = .accept ↔ t.val = 1 := by
      rw [control_eq_iff, controlEquiv_accept]
    by_cases hq : t.val = 1
    · rw [if_pos (ht.2 hq), if_pos hq]
      exact ins_keepAll tm p x _
    · rw [if_neg (fun e => hq (ht.1 e)), if_neg hq]
      rfl
  rw [if_neg h1]
  by_cases h2 : s.val = 2
  · rw [(hsrc .reject).2 h2, if_pos h2]
    simp only [transitionGuard]
    have ht : (controlEquiv tm (Pv p x)).symm t = .reject ↔ t.val = 2 := by
      rw [control_eq_iff, controlEquiv_reject]
    by_cases hq : t.val = 2
    · rw [if_pos (ht.2 hq), if_pos hq]
      exact ins_keepAll tm p x _
    · rw [if_neg (fun e => hq (ht.1 e)), if_neg hq]
      rfl
  rw [if_neg h2]
  obtain ⟨lo, v, h, hc, hh, hv, hl⟩ := decode_sim tm s (by omega)
  have hd : Digits tm p x s.val h := by
    intro i
    unfold dig
    rw [hh]
    exact heightCode_digit tm h i
  have hel : elOf tm p x s.val = labelIndex tm lo := hl
  have hev : evOf tm p x s.val = (varEquiv tm v).val := hv
  rw [hc]
  cases lo with
  | none =>
      rw [if_pos (show elOf tm p x s.val = 0 from hel)]
      simp only [transitionGuard]
      exact ins_halted tm eOut p x s.val t h hd
  | some l =>
      have hne : ¬elOf tm p x s.val = 0 := by
        rw [hel]
        simp [labelIndex]
      rw [if_neg hne]
      simp only [transitionGuard]
      rw [ins_simulation tm p x s.val t h hd]
      symm
      unfold dispatchB
      refine (flatMap_unique _ (Finset.nodup_toList _) l (by simp)
        (fun l' => elOf tm p x s.val = labelIndex tm (some l')) (fun l' _ => ?_)
        _).trans ?_
      · rw [hel]
        exact ⟨fun e => (labelIndex_some_injective tm _ _ e).symm,
          fun e => by rw [e]⟩
      refine flatMap_unique _ (Finset.nodup_toList _) v (by simp)
        (fun v' => evOf tm p x s.val = (varEquiv tm v').val) (fun v' _ => ?_) _
      rw [hev, Fin.val_inj, (varEquiv tm).injective.eq_iff]
      exact eq_comm

/-! ### The whole encoding -/

theorem finals_write (hn : x.length ≤ Pv p x) :
    (BinaryCodec.list BinaryCodec.bool).write (Bits.finalLoop tm eIn eOut x hn) =
      (List.range (Qv tm p x)).flatMap finalB ++ [false] := by
  rw [writeList_eq]
  congr 1
  unfold Bits.finalLoop
  refine flatMap_ofFn _ _ _ _ fun i => ?_
  have e : (controlEquiv tm (Pv p x)).symm i = .reject ↔ i.val = 2 := by
    rw [control_eq_iff, controlEquiv_reject]
  change true :: [decide ((controlEquiv tm (Pv p x)).symm i ≠ .reject)] = finalB i.val
  unfold finalB
  by_cases h : i.val = 2
  · simp [e, h]
  · simp [e, h]

theorem table_write (hn : x.length ≤ Pv p x) :
    IntegerBinary.table.write (Bits.guardLoop tm eIn eOut x hn) =
      (List.range (Qv tm p x)).flatMap (rowB tm eIn eOut p x) ++ [false] := by
  unfold IntegerBinary.table
  rw [writeList_eq]
  congr 1
  unfold Bits.guardLoop
  refine flatMap_ofFn _ _ _ _ fun s => ?_
  unfold IntegerBinary.stateRow IntegerBinary.row rowB
  rw [writeList_eq]
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  rw [writeList_eq]
  have e : (List.ofFn fun target : Fin (Automaton.Q tm (Pv p x)) =>
        PostfixGuard.compile PostfixGuard.slots
          ((reducedAutomaton tm eIn eOut (Pv p x) x hn).guard s 0 target)).flatMap
        (fun c => true :: IntegerBinary.program.write c) =
      (List.range (Qv tm p x)).flatMap fun t =>
        [true] ++ transB tm eIn eOut p x s.val t ++ [false] := by
    refine flatMap_ofFn _ _ _ _ fun t => ?_
    rw [program_write]
    have := ins_trans tm eIn eOut p x hn s t
    change true :: (insBits (code (transitionGuard tm eIn eOut (Pv p x) x hn
      ((controlEquiv tm (Pv p x)).symm s) ((controlEquiv tm (Pv p x)).symm t))) ++
        [false]) = _
    rw [this]
    simp
  rw [e]
  simp

theorem outB_eq_redBits (yes : List Bool → Prop)
    (hdec : PSpace.DecidesInSpace tm eIn eOut p (fun _ => True) yes) :
    outB tm eIn eOut p x = Bits.redBits tm eIn eOut p yes hdec x := by
  have hn : x.length ≤ Pv p x := input_length_le_bound tm eIn eOut p yes hdec x
  have e : Bits.redBits tm eIn eOut p yes hdec x =
      IntegerBinary.constants.write (Bits.constantsLoop tm) ++
        (BinaryCodec.writeNat 1 ++
          ((BinaryCodec.writeNat (Qv tm p x) ++ (BinaryCodec.writeNat (Rv tm p x) ++
              BinaryCodec.writeNat 0)) ++
            ((BinaryCodec.list BinaryCodec.bool).write
                (Bits.finalLoop tm eIn eOut x hn) ++
              IntegerBinary.table.write (Bits.guardLoop tm eIn eOut x hn)))) := rfl
  rw [e, finals_write, table_write]
  unfold outB headerB
  simp only [List.append_assoc]

theorem redBits_polyTime (yes : List Bool → Prop)
    (hdec : PSpace.DecidesInSpace tm eIn eOut p (fun _ => True) yes) :
    PolyTimeComputable (Bits.redBits tm eIn eOut p yes hdec) := by
  have : Bits.redBits tm eIn eOut p yes hdec = outB tm eIn eOut p :=
    funext fun x => (outB_eq_redBits tm eIn eOut p x yes hdec).symm
  rw [this]
  exact outB_polyTime tm eIn eOut p

end

end RegisterAutomata.PSpace.Hard.Encoder
