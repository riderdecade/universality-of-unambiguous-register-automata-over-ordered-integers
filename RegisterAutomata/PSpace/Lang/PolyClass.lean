import RegisterAutomata.PSpace.Lang.LibPoly

/-!
Polynomially bounded evaluation, closed under the AL constructors.

`PB P μ D env e val` says: for every context `a` in the domain `D`, expression
`e` evaluates in environment `env a` to `val a`, with time and space bounded by a
polynomial in the size measure `μ a`.  Programs verified with these rules only
need their values to be proved correct.
-/

namespace RegisterAutomata.PSpace.Lang

open RegisterAutomata.PSpace
open RegisterAutomata.PSpace.Lang.Examples
open RegisterAutomata.PSpace.Lang.Lib

variable {C : Type} {F : Type} [Fintype F] [DecidableEq F] {P : Program F}
  {μ : C → ℕ} {D : C → Prop} {env : C → List V}

/-- `f` is bounded by a polynomial in `μ` on the domain `D`. -/
def Poly (μ : C → ℕ) (D : C → Prop) (f : C → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ a, D a → f a ≤ c * (μ a + 1) ^ d

namespace Poly

theorem mono {f g : C → ℕ} (hg : Poly μ D g) (h : ∀ a, D a → f a ≤ g a) :
    Poly μ D f := by
  obtain ⟨c, d, hc⟩ := hg
  exact ⟨c, d, fun a ha => (h a ha).trans (hc a ha)⟩

theorem const (k : ℕ) : Poly μ D (fun _ => k) :=
  ⟨k, 0, fun _ _ => by simp⟩

theorem measure : Poly μ D μ :=
  ⟨1, 1, fun a _ => by simp⟩

theorem add {f g : C → ℕ} (hf : Poly μ D f) (hg : Poly μ D g) :
    Poly μ D (fun a => f a + g a) := by
  obtain ⟨c1, d1, h1⟩ := hf
  obtain ⟨c2, d2, h2⟩ := hg
  refine ⟨c1 + c2, d1 + d2, fun a ha => ?_⟩
  have e1 : (μ a + 1) ^ d1 ≤ (μ a + 1) ^ (d1 + d2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have e2 : (μ a + 1) ^ d2 ≤ (μ a + 1) ^ (d1 + d2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.add_mul]
  exact Nat.add_le_add ((h1 a ha).trans (Nat.mul_le_mul_left _ e1))
    ((h2 a ha).trans (Nat.mul_le_mul_left _ e2))

theorem mul {f g : C → ℕ} (hf : Poly μ D f) (hg : Poly μ D g) :
    Poly μ D (fun a => f a * g a) := by
  obtain ⟨c1, d1, h1⟩ := hf
  obtain ⟨c2, d2, h2⟩ := hg
  refine ⟨c1 * c2, d1 + d2, fun a ha => ?_⟩
  have := Nat.mul_le_mul (h1 a ha) (h2 a ha)
  refine this.trans (le_of_eq ?_)
  rw [pow_add]
  ring

theorem size {f : C → ℕ} (hf : Poly μ D f) : Poly μ D (fun a => (f a).size) :=
  hf.mono fun a _ => Nat.size_le.mpr Nat.lt_two_pow_self

theorem ite {f g : C → ℕ} (p : C → Prop) [DecidablePred p]
    (hf : Poly μ (fun a => D a ∧ p a) f) (hg : Poly μ (fun a => D a ∧ ¬p a) g) :
    Poly μ D (fun a => if p a then f a else g a) := by
  obtain ⟨c1, d1, h1⟩ := hf
  obtain ⟨c2, d2, h2⟩ := hg
  refine ⟨c1 + c2, d1 + d2, fun a ha => ?_⟩
  have e1 : (μ a + 1) ^ d1 ≤ (μ a + 1) ^ (d1 + d2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have e2 : (μ a + 1) ^ d2 ≤ (μ a + 1) ^ (d1 + d2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.add_mul]
  by_cases hp : p a
  · simp only [if_pos hp]
    exact ((h1 a ⟨ha, hp⟩).trans (Nat.mul_le_mul_left _ e1)).trans
      (Nat.le_add_right _ _)
  · simp only [if_neg hp]
    exact ((h2 a ⟨ha, hp⟩).trans (Nat.mul_le_mul_left _ e2)).trans
      (Nat.le_add_left _ _)

end Poly

/-- Polynomially bounded evaluation of an expression. -/
def PB (P : Program F) (μ : C → ℕ) (D : C → Prop) (env : C → List V)
    (e : Expr F) (val : C → V) : Prop :=
  Poly μ D (fun a => frameSize (env a)) ∧
    ∃ T S : C → ℕ, Poly μ D T ∧ Poly μ D S ∧
      ∀ a, D a → EvalB P (env a) e (val a) (T a) (S a)

def PBL (P : Program F) (μ : C → ℕ) (D : C → Prop) (env : C → List V)
    (es : List (Expr F)) (vals : C → List V) : Prop :=
  Poly μ D (fun a => frameSize (env a)) ∧
    ∃ T S : C → ℕ, Poly μ D T ∧ Poly μ D S ∧
      ∀ a, D a → ListB P (env a) es (vals a) (T a) (S a)

theorem size_le_frameSize {l : List V} {i : ℕ} {v : V} (h : l[i]? = some v) :
    V.size v ≤ frameSize l := by
  have hm : v ∈ l := List.mem_of_getElem? h
  have hs : V.size v ≤ valuesSize l := by
    unfold valuesSize
    exact List.le_sum_of_mem (List.mem_map_of_mem hm)
  unfold frameSize
  omega

theorem allowed_op_size {o : Op} {vals : List V} {v : V}
    (ha : Runtime.AllowedOp o vals.length) (h : evalOp o vals = some v) :
    V.size v ≤ valuesSize vals + 2 := by
  rcases vals with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · cases o <;> first | exact ha.elim | skip
    case nil =>
      simp only [evalOp, Option.some.injEq] at h
      subst h
      simp [sizeList, sizeNil]
  · cases o <;> first | exact ha.elim | skip
    case isNil =>
      cases a with
      | nat n => simp [evalOp] at h
      | list xs =>
          simp only [evalOp, Option.some.injEq] at h
          subst h
          have := sizeBit xs.isEmpty
          omega
    case tail =>
      cases a with
      | nat n => simp [evalOp] at h
      | list xs =>
          simp only [evalOp, Option.some.injEq] at h
          subst h
          cases xs with
          | nil => simp [sizeList, sizeCons, sizeNil]
          | cons y ys =>
              simp only [List.tail_cons, sizeList, sizeCons, sizeNil]
              omega
    case head =>
      cases a with
      | nat n => simp [evalOp] at h
      | list xs =>
          cases xs with
          | nil => simp [evalOp] at h
          | cons y ys =>
              simp only [evalOp, List.head?_cons, Option.some.injEq] at h
              subst h
              simp only [sizeList, sizeCons, sizeNil]
              omega
    case succ =>
      cases a with
      | list xs => simp [evalOp] at h
      | nat n =>
          simp only [evalOp, Option.some.injEq] at h
          subst h
          have : (n + 1).size ≤ n.size + 1 := by
            rw [Nat.size_le, pow_succ]
            have := Nat.lt_size_self n
            omega
          simp only [sizeCons, sizeNil, sizeNat]
          omega
    case pred =>
      cases a with
      | list xs => simp [evalOp] at h
      | nat n =>
          simp only [evalOp, Option.some.injEq] at h
          subst h
          have : (n - 1).size ≤ n.size := Nat.size_le_size (by omega)
          simp only [sizeCons, sizeNil, sizeNat]
          omega
    case isZero =>
      cases a with
      | list xs => simp [evalOp] at h
      | nat n =>
          simp only [evalOp, Option.some.injEq] at h
          subst h
          have : V.size (.nat (if n = 0 then 1 else 0)) ≤ 2 := by
            split <;> simp [V.size]
          omega
  · cases o <;> first | exact ha.elim | skip
    case cons =>
      cases b with
      | nat n => simp [evalOp] at h
      | list xs =>
          simp only [evalOp, Option.some.injEq] at h
          subst h
          simp only [sizeList, sizeCons, sizeNil]
          omega
  · cases o <;> exact ha.elim

namespace PB

theorem env_bound {e : Expr F} {val : C → V} (h : PB P μ D env e val) :
    Poly μ D (fun a => frameSize (env a)) := h.1

/-- The size of the value of a bounded evaluation is polynomial. -/
theorem val_bound {e : Expr F} {val : C → V} (h : PB P μ D env e val) :
    Poly μ D (fun a => V.size (val a)) := by
  obtain ⟨_, T, S, _, hS, he⟩ := h
  exact hS.mono fun a ha => (he a ha).bounds.2

theorem congr {e : Expr F} {val val' : C → V} (h : PB P μ D env e val)
    (hv : ∀ a, D a → val a = val' a) : PB P μ D env e val' := by
  obtain ⟨hf, T, S, hT, hS, he⟩ := h
  exact ⟨hf, T, S, hT, hS, fun a ha => hv a ha ▸ he a ha⟩

theorem var {i : ℕ} {val : C → V}
    (henv : Poly μ D (fun a => frameSize (env a)))
    (h : ∀ a, D a → (env a)[i]? = some (val a)) :
    PB P μ D env (.var i) val :=
  ⟨henv, fun _ => 1, fun a => frameSize (env a), Poly.const 1, henv,
    fun a ha => EvalB.var (h a ha) le_rfl le_rfl (size_le_frameSize (h a ha))⟩

theorem lit (v : V) (henv : Poly μ D (fun a => frameSize (env a))) :
    PB P μ D env (.lit v) (fun _ => v) :=
  ⟨henv, fun _ => 1, fun a => frameSize (env a) + V.size v, Poly.const 1,
    henv.add (Poly.const _),
    fun _ _ => EvalB.lit le_rfl (by dsimp only; omega) (by dsimp only; omega)⟩

theorem nil_list (henv : Poly μ D (fun a => frameSize (env a))) :
    PBL P μ D env [] (fun _ => []) :=
  ⟨henv, fun _ => 0, fun a => frameSize (env a), Poly.const 0, henv,
    fun _ _ => ListB.nil le_rfl⟩

theorem cons_list {e : Expr F} {es : List (Expr F)} {v : C → V}
    {vs : C → List V} (he : PB P μ D env e v) (hes : PBL P μ D env es vs) :
    PBL P μ D env (e :: es) (fun a => v a :: vs a) := by
  obtain ⟨hf, Te, Se, hTe, hSe, h1⟩ := he
  obtain ⟨_, Ts, Ss, hTs, hSs, h2⟩ := hes
  refine ⟨hf, fun a => Te a + Ts a, fun a => Se a + Se a + Ss a, hTe.add hTs,
    (hSe.add hSe).add hSs, fun a ha => ?_⟩
  have b := (h1 a ha).bounds
  exact ListB.cons ((h1 a ha).mono le_rfl (by dsimp only; omega)) (h2 a ha) (by dsimp only; omega)

theorem op {o : Op} {es : List (Expr F)} {vals : C → List V} {val : C → V}
    (hes : PBL P μ D env es vals)
    (ha : ∀ a, D a → Runtime.AllowedOp o (vals a).length)
    (h : ∀ a, D a → evalOp o (vals a) = some (val a)) :
    PB P μ D env (.op o es) val := by
  obtain ⟨hf, T, S, hT, hS, he⟩ := hes
  refine ⟨hf, fun a => T a + 1, fun a => S a + S a + 2, hT.add (Poly.const 1),
    (hS.add hS).add (Poly.const 2), fun a had => ?_⟩
  have b := (he a had).bounds
  have s := allowed_op_size (ha a had) (h a had)
  have l : ListB P (env a) es (vals a) (T a) (S a + S a + 2) := by
    obtain ⟨t, sp, hh, ht, hsp⟩ := he a had
    exact ⟨t, sp, hh, ht, by omega⟩
  exact EvalB.op l (h a had) (by dsimp only; omega)

/-- A unary operation. -/
theorem op1 {o : Op} {e : Expr F} {v val : C → V} (he : PB P μ D env e v)
    (ha : Runtime.AllowedOp o 1) (h : ∀ a, D a → evalOp o [v a] = some (val a)) :
    PB P μ D env (.op o [e]) val :=
  op (cons_list he (nil_list he.env_bound)) (fun _ _ => ha) h

/-- `cons` of a head value onto a list value. -/
theorem cons {e l : Expr F} {v : C → V} {vs : C → List V}
    (he : PB P μ D env e v) (hl : PB P μ D env l (fun a => .list (vs a))) :
    PB P μ D env (.op .cons [e, l]) (fun a => .list (v a :: vs a)) :=
  op (cons_list he (cons_list hl (nil_list he.env_bound)))
    (fun _ _ => by simp [Runtime.AllowedOp]) (fun _ _ => by simp [evalOp])

theorem ite {c y n : Expr F} {v1 v2 : C → V} (p : C → Prop) [DecidablePred p]
    (hc : PB P μ D env c (fun a => .nat (if p a then 1 else 0)))
    (hy : PB P μ (fun a => D a ∧ p a) env y v1)
    (hn : PB P μ (fun a => D a ∧ ¬p a) env n v2) :
    PB P μ D env (.ite c y n) (fun a => if p a then v1 a else v2 a) := by
  obtain ⟨hf, Tc, Sc, hTc, hSc, h1⟩ := hc
  obtain ⟨_, Ty, Sy, hTy, hSy, h2⟩ := hy
  obtain ⟨_, Tn, Sn, hTn, hSn, h3⟩ := hn
  refine ⟨hf, fun a => Tc a + (if p a then Ty a else Tn a) + 1,
    fun a => Sc a + (if p a then Sy a else Sn a),
    (hTc.add (Poly.ite p hTy hTn)).add (Poly.const 1),
    hSc.add (Poly.ite p hSy hSn), fun a ha => ?_⟩
  by_cases hp : p a
  · simp only [if_pos hp]
    have hc' := h1 a ha
    simp only [if_pos hp] at hc'
    exact EvalB.iteTrue (hc'.mono le_rfl (by omega))
      ((h2 a ⟨ha, hp⟩).mono le_rfl (by omega))
  · simp only [if_neg hp]
    have hc' := h1 a ha
    simp only [if_neg hp] at hc'
    exact EvalB.iteFalse (hc'.mono le_rfl (by omega))
      ((h3 a ⟨ha, hp⟩).mono le_rfl (by omega))

/-- The environment after binding a polynomially bounded value stays bounded. -/
theorem env_cons {e : Expr F} {v : C → V} (h : PB P μ D env e v) :
    Poly μ D (fun a => frameSize (v a :: env a)) :=
  ((h.env_bound.add h.val_bound).add (Poly.const 1)).mono fun a _ => by
    rw [frameSize_cons1]
    omega

theorem letE {value body : Expr F} {v w : C → V} (h1 : PB P μ D env value v)
    (h2 : PB P μ D (fun a => v a :: env a) body w) :
    PB P μ D env (.letE value body) w := by
  have hf := h1.env_bound
  obtain ⟨_, T1, S1, hT1, hS1, e1⟩ := h1
  obtain ⟨_, T2, S2, hT2, hS2, e2⟩ := h2
  refine ⟨hf, fun a => T1 a + T2 a + 1,
    fun a => S1 a + S2 a + (frameSize (env a) + 1), (hT1.add hT2).add (Poly.const 1),
    (hS1.add hS2).add (hf.add (Poly.const 1)), fun a ha => ?_⟩
  exact EvalB.letE (e1 a ha) (e2 a ha) (by dsimp only; omega)
    (by dsimp only [savedFrameSize]; omega)

/-- A loop with a polynomially bounded number of iterations. -/
theorem fold {count init body : Expr F} (N : C → ℕ) (acc : C → ℕ → V)
    (hN : Poly μ D N)
    (hc : PB P μ D env count (fun a => .nat (N a)))
    (hi : PB P μ D env init (fun a => acc a 0))
    (hb : PB P (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < N q.1)
      (fun q => .nat q.2 :: acc q.1 q.2 :: env q.1) body
      (fun q => acc q.1 (q.2 + 1))) :
    PB P μ D env (.fold count init body) (fun a => acc a (N a)) := by
  have hf := hc.env_bound
  obtain ⟨_, Tc, Sc, hTc, hSc, ec⟩ := hc
  obtain ⟨_, Ti, Si, hTi, hSi, ei⟩ := hi
  obtain ⟨_, Tb, Sb, hTb, hSb, eb⟩ := hb
  obtain ⟨ct, dt, htb⟩ := hTb
  obtain ⟨cs, ds, hsb⟩ := hSb
  set TB : C → ℕ := fun a => ct * (μ a + 1) ^ dt with hTB
  set SB : C → ℕ := fun a => cs * (μ a + 1) ^ ds with hSB
  have pTB : Poly μ D TB := ⟨ct, dt, fun _ _ => le_rfl⟩
  have pSB : Poly μ D SB := ⟨cs, ds, fun _ _ => le_rfl⟩
  set A : C → ℕ := fun a => Si a + SB a with hA
  have pA : Poly μ D A := hSi.add pSB
  set NS : C → ℕ := fun a => N a + 1 with hNS
  have pNS : Poly μ D NS := hN.add (Poly.const 1)
  set FS : C → ℕ := fun a =>
    SB a + frameSize (env a) + (NS a + NS a) + (A a + A a) + 1 with hFS
  have pFS : Poly μ D FS :=
    (((pSB.add hf).add (pNS.add pNS)).add (pA.add pA)).add (Poly.const 1)
  set S : C → ℕ := fun a => FS a + Sc a + Si a + NS a with hS
  have pS : Poly μ D S := ((pFS.add hSc).add hSi).add pNS
  set T : C → ℕ := fun a => Tc a + Ti a + N a * (TB a + 1) + 1 with hT
  have pT : Poly μ D T :=
    ((hTc.add hTi).add (hN.mul (pTB.add (Poly.const 1)))).add (Poly.const 1)
  refine ⟨hf, T, S, pT, pS, fun a ha => ?_⟩
  have step : ∀ i, i < N a →
      EvalB P (.nat i :: acc a i :: env a) body (acc a (i + 1)) (TB a) (SB a) :=
    fun i hi => (eb (a, i) ⟨ha, hi⟩).mono (htb (a, i) ⟨ha, hi⟩) (hsb (a, i) ⟨ha, hi⟩)
  have hacc : ∀ i, i ≤ N a → V.size (acc a i) ≤ A a := by
    intro i hi
    cases i with
    | zero => exact le_trans (ei a ha).bounds.2 (Nat.le_add_right _ _)
    | succ i =>
        exact le_trans (step i (by omega)).bounds.2 (Nat.le_add_left _ _)
  have hsz : (N a).size ≤ N a := Nat.size_le.mpr Nat.lt_two_pow_self
  have hfold := FoldB.of_steps (P := P) (env := env a) (body := body) (acc a)
    (N a) (TB a) (SB a) (A a) (NS a) (S a) step hacc
    (by simp only [hNS]; omega) (by simp only [hS, hFS]; omega)
  have hnsize : V.size (.nat (N a)) ≤ NS a := by
    rw [sizeNat]
    simp only [hNS]
    omega
  exact EvalB.fold ((ec a ha).mono le_rfl (by simp only [hS]; omega)) (ei a ha)
    hfold (by simp only [hS]; omega)

end PB

/-- A polynomially bounded main body gives polynomial-time computability. -/
theorem polyTime_of_PB (P : Program F) (hP : Runtime.AllowedProgram P)
    (ha : P.arity P.main = 1) (f : List Bool → List Bool)
    (h : PB P (fun x : List Bool => x.length) (fun _ => True)
      (fun x => [bitsV x]) (P.body P.main) (fun x => bitsV (f x))) :
    PolyTimeComputable f := by
  obtain ⟨_, T, S, ⟨cT, dT, hT⟩, ⟨cS, dS, hS⟩, he⟩ := h
  apply polyTime_of_al P
    (Polynomial.C (cT + cS + 5) * (Polynomial.X + 1) ^ (dT + dS + 1)) f
  intro x
  obtain ⟨t, sp, hh, ht, hsp⟩ := EvalB.main (he x trivial) ha
  have hev : (Polynomial.C (cT + cS + 5) * (Polynomial.X + 1) ^ (dT + dS + 1) :
      Polynomial ℕ).eval x.length = (cT + cS + 5) * (x.length + 1) ^ (dT + dS + 1) := by
    simp [Polynomial.eval_mul, Polynomial.eval_pow]
  set m := x.length + 1 with hm
  set Z := m ^ (dT + dS + 1) with hZ
  have z1 : m ^ dT ≤ Z := Nat.pow_le_pow_right (by omega) (by omega)
  have z2 : m ^ dS ≤ Z := Nat.pow_le_pow_right (by omega) (by omega)
  have z3 : m ≤ Z := by
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ Z := Nat.pow_le_pow_right (by omega) (by omega)
  have b1 : T x ≤ cT * Z := (hT x trivial).trans (Nat.mul_le_mul_left _ z1)
  have b2 : S x ≤ cS * Z := (hS x trivial).trans (Nat.mul_le_mul_left _ z2)
  have e : (cT + cS + 5) * Z = cT * Z + cS * Z + 5 * Z := by ring
  have hsz := size_bitsV_le x
  refine ⟨t, sp, ⟨hP, hh⟩, ?_, ?_⟩
  · rw [hev, e]
    omega
  · rw [hev, e]
    omega

end RegisterAutomata.PSpace.Lang
