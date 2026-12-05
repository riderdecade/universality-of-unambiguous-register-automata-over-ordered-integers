import RegisterAutomata.PSpace.Lang.PolyEmit

/-!
Polynomial-space evaluation with unrestricted time.

`SB P μ D R env e val`: for every context `a` in `D`, the expression `e`
evaluates to `val a` using space at most `S a + R a`, where `S` is polynomial in
`μ`.  The reserve `R` is arbitrary; it accounts for the space of recursive
calls, so that a recursive function body needs to be verified only once.
-/

namespace RegisterAutomata.PSpace.Lang

open RegisterAutomata.PSpace
open RegisterAutomata.PSpace.Lang.Examples
open RegisterAutomata.PSpace.Lang.Lib

variable {C : Type} {F : Type} [Fintype F] [DecidableEq F] {P : Program F}
  {μ : C → ℕ} {D : C → Prop} {R : C → ℕ} {env : C → List V}

structure SB (P : Program F) (μ : C → ℕ) (D : C → Prop) (R : C → ℕ)
    (env : C → List V) (e : Expr F) (val : C → V) : Prop where
  frame : Poly μ D (fun a => frameSize (env a))
  vsize : Poly μ D (fun a => V.size (val a))
  run : ∃ S : C → ℕ, Poly μ D S ∧
    ∀ a, D a → ∃ T, EvalB P (env a) e (val a) T (S a + R a)

structure SBL (P : Program F) (μ : C → ℕ) (D : C → Prop) (R : C → ℕ)
    (env : C → List V) (es : List (Expr F)) (vals : C → List V) : Prop where
  frame : Poly μ D (fun a => frameSize (env a))
  vsize : Poly μ D (fun a => valuesSize (vals a))
  run : ∃ S : C → ℕ, Poly μ D S ∧
    ∀ a, D a → ∃ T, ListB P (env a) es (vals a) T (S a + R a)

namespace SB

theorem congr {e : Expr F} {val val' : C → V} (h : SB P μ D R env e val)
    (hv : ∀ a, D a → val a = val' a) : SB P μ D R env e val' := by
  obtain ⟨S, hS, he⟩ := h.run
  refine ⟨h.frame, h.vsize.mono fun a ha => by rw [hv a ha], S, hS, fun a ha => ?_⟩
  rw [← hv a ha]
  exact he a ha

theorem restrict {e : Expr F} {val : C → V} (h : SB P μ D R env e val)
    {D' : C → Prop} (hD : ∀ a, D' a → D a) : SB P μ D' R env e val := by
  obtain ⟨S, hS, he⟩ := h.run
  exact ⟨h.frame.restrict hD, h.vsize.restrict hD, S, hS.restrict hD,
    fun a ha => he a (hD a ha)⟩

theorem var {i : ℕ} {val : C → V} (henv : Poly μ D (fun a => frameSize (env a)))
    (h : ∀ a, D a → (env a)[i]? = some (val a)) :
    SB P μ D R env (.var i) val :=
  ⟨henv, henv.mono fun a ha => size_le_frameSize (h a ha),
    fun a => frameSize (env a), henv, fun a ha =>
      ⟨1, EvalB.var (h a ha) le_rfl (by (try dsimp only); omega)
        (le_trans (size_le_frameSize (h a ha)) (Nat.le_add_right _ _))⟩⟩

theorem lit (v : V) (henv : Poly μ D (fun a => frameSize (env a))) :
    SB P μ D R env (.lit v) (fun _ => v) :=
  ⟨henv, Poly.const _, fun a => frameSize (env a) + V.size v,
    henv.add (Poly.const _),
    fun _ _ => ⟨1, EvalB.lit le_rfl (by (try dsimp only); omega) (by (try dsimp only); omega)⟩⟩

theorem nil_list (henv : Poly μ D (fun a => frameSize (env a))) :
    SBL P μ D R env [] (fun _ => []) :=
  ⟨henv, Poly.const 0, fun a => frameSize (env a), henv,
    fun _ _ => ⟨0, ListB.nil (by (try dsimp only); omega)⟩⟩

theorem cons_list {e : Expr F} {es : List (Expr F)} {v : C → V}
    {vs : C → List V} (he : SB P μ D R env e v) (hes : SBL P μ D R env es vs) :
    SBL P μ D R env (e :: es) (fun a => v a :: vs a) := by
  obtain ⟨Se, hSe, h1⟩ := he.run
  obtain ⟨Ss, hSs, h2⟩ := hes.run
  refine ⟨he.frame, (he.vsize.add hes.vsize).mono fun a _ => by rw [sizeCons],
    fun a => Se a + Ss a + V.size (v a), (hSe.add hSs).add he.vsize,
    fun a ha => ?_⟩
  obtain ⟨Te, e1⟩ := h1 a ha
  obtain ⟨Ts, e2⟩ := h2 a ha
  exact ⟨Te + Ts, ListB.cons (e1.mono le_rfl (by (try dsimp only); omega)) e2 (by (try dsimp only); omega)⟩

theorem op {o : Op} {es : List (Expr F)} {vals : C → List V} {val : C → V}
    (hes : SBL P μ D R env es vals)
    (ha : ∀ a, D a → Runtime.AllowedOp o (vals a).length)
    (h : ∀ a, D a → evalOp o (vals a) = some (val a)) :
    SB P μ D R env (.op o es) val := by
  obtain ⟨S, hS, he⟩ := hes.run
  have pv : Poly μ D (fun a => V.size (val a)) :=
    (hes.vsize.add (Poly.const 2)).mono fun a had =>
      allowed_op_size (ha a had) (h a had)
  refine ⟨hes.frame, pv, fun a => S a + valuesSize (vals a) + 2,
    (hS.add hes.vsize).add (Poly.const 2), fun a had => ?_⟩
  obtain ⟨T, t, sp, hh, ht, hsp⟩ := he a had
  have b : frameSize (env a) + valuesSize (vals a) ≤ S a + R a :=
    ListB.bounds ⟨t, sp, hh, ht, hsp⟩
  have s := allowed_op_size (ha a had) (h a had)
  have l : ListB P (env a) es (vals a) T (S a + valuesSize (vals a) + 2 + R a) :=
    ⟨t, sp, hh, ht, by omega⟩
  exact ⟨T + 1, EvalB.op l (h a had) (by (try dsimp only); omega)⟩

theorem op1 {o : Op} {e : Expr F} {v val : C → V} (he : SB P μ D R env e v)
    (ha : Runtime.AllowedOp o 1) (h : ∀ a, D a → evalOp o [v a] = some (val a)) :
    SB P μ D R env (.op o [e]) val :=
  op (cons_list he (nil_list he.frame)) (fun _ _ => ha) h

theorem cons {e l : Expr F} {v : C → V} {vs : C → List V}
    (he : SB P μ D R env e v) (hl : SB P μ D R env l (fun a => .list (vs a))) :
    SB P μ D R env (.op .cons [e, l]) (fun a => .list (v a :: vs a)) :=
  op (cons_list he (cons_list hl (nil_list he.frame)))
    (fun _ _ => by simp [Runtime.AllowedOp]) (fun _ _ => by simp [evalOp])

theorem ite {c y n : Expr F} {v1 v2 : C → V} (p : C → Prop) [DecidablePred p]
    (hc : SB P μ D R env c (fun a => .nat (if p a then 1 else 0)))
    (hy : SB P μ (fun a => D a ∧ p a) R env y v1)
    (hn : SB P μ (fun a => D a ∧ ¬p a) R env n v2) :
    SB P μ D R env (.ite c y n) (fun a => if p a then v1 a else v2 a) := by
  obtain ⟨Sc, hSc, h1⟩ := hc.run
  obtain ⟨Sy, hSy, h2⟩ := hy.run
  obtain ⟨Sn, hSn, h3⟩ := hn.run
  have pv : Poly μ D (fun a => V.size (if p a then v1 a else v2 a)) :=
    (Poly.ite p hy.vsize hn.vsize).mono fun a _ => by
      by_cases h : p a <;> simp [h]
  refine ⟨hc.frame, pv, fun a => Sc a + (if p a then Sy a else Sn a),
    hSc.add (Poly.ite p hSy hSn), fun a ha => ?_⟩
  obtain ⟨Tc, ec⟩ := h1 a ha
  by_cases hp : p a
  · obtain ⟨T, e⟩ := h2 a ⟨ha, hp⟩
    simp only [if_pos hp] at ec ⊢
    exact ⟨_, EvalB.iteTrue (ec.mono le_rfl (by (try dsimp only); omega)) (e.mono le_rfl (by (try dsimp only); omega))⟩
  · obtain ⟨T, e⟩ := h3 a ⟨ha, hp⟩
    simp only [if_neg hp] at ec ⊢
    exact ⟨_, EvalB.iteFalse (ec.mono le_rfl (by (try dsimp only); omega)) (e.mono le_rfl (by (try dsimp only); omega))⟩

theorem letE {value body : Expr F} {v w : C → V} (h1 : SB P μ D R env value v)
    (h2 : SB P μ D R (fun a => v a :: env a) body w) :
    SB P μ D R env (.letE value body) w := by
  obtain ⟨S1, hS1, e1⟩ := h1.run
  obtain ⟨S2, hS2, e2⟩ := h2.run
  refine ⟨h1.frame, h2.vsize, fun a => S1 a + S2 a + (frameSize (env a) + 1),
    (hS1.add hS2).add (h1.frame.add (Poly.const 1)), fun a ha => ?_⟩
  obtain ⟨T1, x1⟩ := e1 a ha
  obtain ⟨T2, x2⟩ := e2 a ha
  exact ⟨_, EvalB.letE x1 x2 (by (try dsimp only); omega) (by (try dsimp only); simp only [savedFrameSize]; omega)⟩

/-- The environment after a binding stays polynomially bounded. -/
theorem env_cons {e : Expr F} {v : C → V} (h : SB P μ D R env e v) :
    Poly μ D (fun a => frameSize (v a :: env a)) :=
  ((h.frame.add h.vsize).add (Poly.const 1)).mono fun a _ => by
    rw [frameSize_cons1]
    omega

/-- A call whose body evaluation fits in the reserve. -/
theorem callRec {f : F} {es : List (Expr F)} {vals : C → List V} {w : C → V}
    (hes : SBL P μ D R env es vals)
    (ha : ∀ a, D a → (vals a).length = P.arity f)
    (pw : Poly μ D (fun a => V.size (w a)))
    (hb : ∀ a, D a → ∃ T, EvalB P (vals a) (P.body f) (w a) T (R a)) :
    SB P μ D R env (.call f es) w := by
  obtain ⟨S, hS, he⟩ := hes.run
  refine ⟨hes.frame, pw, fun a => S a + (frameSize (env a) + 1),
    hS.add (hes.frame.add (Poly.const 1)), fun a had => ?_⟩
  obtain ⟨Ta, xa⟩ := he a had
  obtain ⟨Tb, xb⟩ := hb a had
  exact ⟨_, EvalB.call xa (ha a had) xb (by (try dsimp only); omega)
    (by (try dsimp only); simp only [savedFrameSize]; omega)⟩

theorem call {f : F} {es : List (Expr F)} {vals : C → List V} {w : C → V}
    (hes : SBL P μ D R env es vals)
    (ha : ∀ a, D a → (vals a).length = P.arity f)
    (hb : SB P μ D R vals (P.body f) w) : SB P μ D R env (.call f es) w := by
  obtain ⟨S, hS, he⟩ := hes.run
  obtain ⟨Sb, hSb, e2⟩ := hb.run
  refine ⟨hes.frame, hb.vsize, fun a => S a + Sb a + (frameSize (env a) + 1),
    (hS.add hSb).add (hes.frame.add (Poly.const 1)), fun a had => ?_⟩
  obtain ⟨Ta, xa⟩ := he a had
  obtain ⟨Tb, xb⟩ := e2 a had
  exact ⟨_, EvalB.call xa (ha a had) xb (by (try dsimp only); omega)
    (by (try dsimp only); simp only [savedFrameSize]; omega)⟩

/-- A loop; the number of iterations is arbitrary. -/
theorem fold {count init body : Expr F} (N : C → ℕ) (acc : C → ℕ → V)
    (hc : SB P μ D R env count (fun a => .nat (N a)))
    (hi : SB P μ D R env init (fun a => acc a 0))
    (hb : SB P (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < N q.1)
      (fun q => R q.1) (fun q => .nat q.2 :: acc q.1 q.2 :: env q.1) body
      (fun q => acc q.1 (q.2 + 1))) :
    SB P μ D R env (.fold count init body) (fun a => acc a (N a)) := by
  obtain ⟨Sc, hSc, ec⟩ := hc.run
  obtain ⟨Si, hSi, ei⟩ := hi.run
  obtain ⟨Sb, ⟨cs, ds, hsb⟩, eb⟩ := hb.run
  obtain ⟨cv, dv, hvb⟩ := hb.vsize
  set SS : C → ℕ := fun a => cs * (μ a + 1) ^ ds with hSS
  set VB : C → ℕ := fun a => cv * (μ a + 1) ^ dv with hVB
  have pSS : Poly μ D SS := ⟨cs, ds, fun _ _ => le_rfl⟩
  have pVB : Poly μ D VB := ⟨cv, dv, fun _ _ => le_rfl⟩
  set A : C → ℕ := fun a => V.size (acc a 0) + VB a with hA
  have pA : Poly μ D A := hi.vsize.add pVB
  set NS : C → ℕ := fun a => V.size (.nat (N a)) with hNS
  have pNS : Poly μ D NS := hc.vsize
  set FS : C → ℕ := fun a =>
    SS a + frameSize (env a) + (NS a + NS a) + (A a + A a) + 1 with hFS
  have pFS : Poly μ D FS :=
    (((pSS.add hc.frame).add (pNS.add pNS)).add (pA.add pA)).add (Poly.const 1)
  set S : C → ℕ := fun a => FS a + Sc a + Si a + NS a with hS
  have pS : Poly μ D S := ((pFS.add hSc).add hSi).add pNS
  have hacc : ∀ a, D a → ∀ i, i ≤ N a → V.size (acc a i) ≤ A a := by
    intro a ha i hi'
    cases i with
    | zero => exact Nat.le_add_right _ _
    | succ i =>
        exact le_trans (hvb (a, i) ⟨ha, show i < N a by omega⟩) (Nat.le_add_left _ _)
  have pres : Poly μ D (fun a => V.size (acc a (N a))) :=
    pA.mono fun a ha => hacc a ha (N a) le_rfl
  refine ⟨hc.frame, pres, S, pS, fun a ha => ?_⟩
  have times : ∀ i, ∃ T, i < N a →
      EvalB P (.nat i :: acc a i :: env a) body (acc a (i + 1)) T (SS a + R a) := by
    intro i
    by_cases h : i < N a
    · obtain ⟨T, x⟩ := eb (a, i) ⟨ha, h⟩
      have := hsb (a, i) ⟨ha, h⟩
      exact ⟨T, fun _ => x.mono le_rfl (Nat.add_le_add_right this _)⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose T hT using times
  set TB := (Finset.range (N a)).sup T with hTB
  have step : ∀ i, i < N a →
      EvalB P (.nat i :: acc a i :: env a) body (acc a (i + 1)) TB (SS a + R a) :=
    fun i h => (hT i h).mono
      (Finset.le_sup (f := T) (Finset.mem_range.2 h)) le_rfl
  have hnsize : (N a).size ≤ NS a := by
    simp only [hNS, sizeNat]
    omega
  have hfold := FoldB.of_steps (P := P) (env := env a) (body := body) (acc a)
    (N a) TB (SS a + R a) (A a) (NS a) (S a + R a) step (hacc a ha)
    (by simp only [hNS, sizeNat]; omega) (by simp only [hS, hFS]; omega)
  obtain ⟨Tc, xc⟩ := ec a ha
  obtain ⟨Ti, xi⟩ := ei a ha
  have hn : V.size (.nat (N a)) = NS a := rfl
  exact ⟨_, EvalB.fold (xc.mono le_rfl (by simp only [hS]; omega))
    (xi.mono le_rfl (show Si a + R a ≤ Si a + R a from le_rfl)) hfold
    (by rw [hn]; simp only [hS]; omega)⟩

end SB

end RegisterAutomata.PSpace.Lang
