import RegisterAutomata.PSpace.Lang.Wrappers

/-!
# Compositional evaluation rules with resource bounds

`EvalB P env e v T S` says that `e` evaluates to `v` in at most `T` source
steps using at most `S` source space.  The rules below compose such bounds; the
programs for the complexity results are verified with them.
-/

namespace RegisterAutomata.PSpace.Lang

variable {F : Type} [Fintype F] [DecidableEq F] {P : Program F}

def EvalB (P : Program F) (env : List V) (e : Expr F) (v : V) (T S : ℕ) : Prop :=
  ∃ t sp, SourceEval P env e v t sp ∧ t ≤ T ∧ sp ≤ S

def ListB (P : Program F) (env : List V) (es : List (Expr F)) (vs : List V)
    (T S : ℕ) : Prop :=
  ∃ t sp, SourceEvalList P env es vs t sp ∧ t ≤ T ∧ sp ≤ S

def FoldB (P : Program F) (env : List V) (body : Expr F) (i n : ℕ) (acc out : V)
    (T S : ℕ) : Prop :=
  ∃ t sp, SourceFold P env body i n acc out t sp ∧ t ≤ T ∧ sp ≤ S

theorem EvalB.mono {env : List V} {e : Expr F} {v : V} {T S T' S' : ℕ}
    (h : EvalB P env e v T S) (hT : T ≤ T') (hS : S ≤ S') :
    EvalB P env e v T' S' := by
  obtain ⟨t, sp, h, ht, hsp⟩ := h
  exact ⟨t, sp, h, ht.trans hT, hsp.trans hS⟩

theorem EvalB.bounds {env : List V} {e : Expr F} {v : V} {T S : ℕ}
    (h : EvalB P env e v T S) : frameSize env ≤ S ∧ V.size v ≤ S := by
  obtain ⟨t, sp, h, _, hsp⟩ := h
  have := h.space_lower
  omega

theorem ListB.bounds {env : List V} {es : List (Expr F)} {vs : List V} {T S : ℕ}
    (h : ListB P env es vs T S) : frameSize env + valuesSize vs ≤ S := by
  obtain ⟨t, sp, h, _, hsp⟩ := h
  have := h.space_lower
  omega

theorem EvalB.var {env : List V} {i : ℕ} {v : V} {T S : ℕ}
    (hget : env[i]? = some v) (hT : 1 ≤ T) (hf : frameSize env ≤ S)
    (hv : V.size v ≤ S) : EvalB P env (.var i) v T S :=
  ⟨1, _, SourceEval.var hget, hT, max_le hf hv⟩

theorem EvalB.lit {env : List V} {v : V} {T S : ℕ}
    (hT : 1 ≤ T) (hf : frameSize env ≤ S) (hv : V.size v ≤ S) :
    EvalB P env (.lit v) v T S :=
  ⟨1, _, SourceEval.lit, hT, max_le hf hv⟩

theorem EvalB.op {env : List V} {o : Op} {args : List (Expr F)} {vals : List V}
    {v : V} {T S : ℕ} (hargs : ListB P env args vals T S)
    (hop : evalOp o vals = some v)
    (hs : frameSize env + valuesSize vals + V.size v ≤ S) :
    EvalB P env (.op o args) v (T + 1) S := by
  obtain ⟨t, sp, h, ht, hsp⟩ := hargs
  exact ⟨t + 1, _, SourceEval.op h hop, by omega, max_le hsp hs⟩

theorem EvalB.iteTrue {env : List V} {c y n : Expr F} {v : V} {Tc T S : ℕ}
    (hc : EvalB P env c (.nat 1) Tc S) (hy : EvalB P env y v T S) :
    EvalB P env (.ite c y n) v (Tc + T + 1) S := by
  have hb := hy.bounds
  obtain ⟨tc, sc, hc, htc, hsc⟩ := hc
  obtain ⟨t, sp, hy, ht, hsp⟩ := hy
  exact ⟨tc + t + 1, _, SourceEval.iteTrue hc hy, by omega,
    max_le hsc (max_le hsp (max_le hb.1 hb.2))⟩

theorem EvalB.iteFalse {env : List V} {c y n : Expr F} {v : V} {Tc T S : ℕ}
    (hc : EvalB P env c (.nat 0) Tc S) (hn : EvalB P env n v T S) :
    EvalB P env (.ite c y n) v (Tc + T + 1) S := by
  have hb := hn.bounds
  obtain ⟨tc, sc, hc, htc, hsc⟩ := hc
  obtain ⟨t, sp, hn, ht, hsp⟩ := hn
  exact ⟨tc + t + 1, _, SourceEval.iteFalse hc hn, by omega,
    max_le hsc (max_le hsp (max_le hb.1 hb.2))⟩

theorem EvalB.letE {env : List V} {value body : Expr F} {a v : V}
    {Ta T Sa S' S : ℕ} (ha : EvalB P env value a Ta Sa)
    (hb : EvalB P (a :: env) body v T S') (hSa : Sa ≤ S)
    (hS : S' + savedFrameSize env ≤ S) :
    EvalB P env (.letE value body) v (Ta + T + 1) S := by
  have h1 := ha.bounds
  have h2 := hb.bounds
  obtain ⟨ta, sa, ha, hta, hsa⟩ := ha
  obtain ⟨t, sp, hb, ht, hsp⟩ := hb
  refine ⟨ta + t + 1, _, SourceEval.letE ha hb, by omega, ?_⟩
  refine max_le (hsa.trans hSa) (max_le (by omega) (max_le (by omega)
    (max_le (by omega) (by omega))))

theorem EvalB.call {env : List V} {f : F} {args : List (Expr F)} {values : List V}
    {v : V} {Ta T Sa S' S : ℕ} (hargs : ListB P env args values Ta Sa)
    (harity : values.length = P.arity f)
    (hbody : EvalB P values (P.body f) v T S') (hSa : Sa ≤ S)
    (hS : S' + savedFrameSize env ≤ S) :
    EvalB P env (.call f args) v (Ta + T + 1) S := by
  have h1 := hargs.bounds
  have h2 := hbody.bounds
  obtain ⟨ta, sa, ha, hta, hsa⟩ := hargs
  obtain ⟨t, sp, hb, ht, hsp⟩ := hbody
  refine ⟨ta + t + 1, _, SourceEval.call ha harity hb, by omega, ?_⟩
  refine max_le (hsa.trans hSa) (max_le (by omega) (max_le (by omega)
    (max_le (by omega) (by omega))))

theorem ListB.nil {env : List V} {T S : ℕ} (hf : frameSize env ≤ S) :
    ListB P env [] [] T S :=
  ⟨0, _, SourceEvalList.nil, by omega, hf⟩

theorem ListB.cons {env : List V} {e : Expr F} {es : List (Expr F)} {v : V}
    {vs : List V} {Te Ts S' S : ℕ} (he : EvalB P env e v Te S)
    (hes : ListB P env es vs Ts S') (hS : S' + V.size v ≤ S) :
    ListB P env (e :: es) (v :: vs) (Te + Ts) S := by
  have h2 := hes.bounds
  obtain ⟨te, se, he, hte, hse⟩ := he
  obtain ⟨ts, ss, hes, hts, hss⟩ := hes
  refine ⟨te + ts, _, SourceEvalList.cons he hes, by omega, ?_⟩
  exact max_le hse (max_le (by omega) (by omega))

/-- A one-element argument list. -/
theorem ListB.one {env : List V} {e : Expr F} {v : V} {T S : ℕ}
    (he : EvalB P env e v T S) (hS : frameSize env + V.size v ≤ S) :
    ListB P env [e] [v] T S := by
  have := ListB.cons (es := []) (vs := []) (Ts := 0) (S' := frameSize env) he
    (ListB.nil le_rfl) hS
  simpa using this

/-- A two-element argument list. -/
theorem ListB.two {env : List V} {e1 e2 : Expr F} {v1 v2 : V} {T1 T2 S2 S : ℕ}
    (h1 : EvalB P env e1 v1 T1 S) (h2 : EvalB P env e2 v2 T2 S2)
    (hS : S2 + V.size v1 ≤ S)
    (hS' : frameSize env + V.size v2 + V.size v1 ≤ S) :
    ListB P env [e1, e2] [v1, v2] (T1 + T2) S := by
  have hl : ListB P env [e2] [v2] T2 (max S2 (frameSize env + V.size v2)) :=
    ListB.one (h2.mono le_rfl (le_max_left _ _)) (le_max_right _ _)
  exact ListB.cons h1 hl (by omega)

/-- A unary operation applied to a variable. -/
theorem EvalB.op1var {env : List V} {o : Op} {i : ℕ} {v w : V} {T S : ℕ}
    (hget : env[i]? = some v) (hop : evalOp o [v] = some w) (hT : 2 ≤ T)
    (hS : frameSize env + V.size v + V.size w ≤ S) :
    EvalB P env (.op o [.var i]) w T S := by
  have hv : EvalB P env (.var i) v 1 S :=
    EvalB.var hget le_rfl (by omega) (by omega)
  have := EvalB.op (ListB.one hv (by omega)) hop
    (by simp [valuesSize]; omega)
  exact this.mono (by omega) le_rfl

theorem FoldB.zero {env : List V} {body : Expr F} {i : ℕ} {acc : V} {T S : ℕ}
    (hS : frameSize env + V.size acc + i.size ≤ S) :
    FoldB P env body i 0 acc acc T S :=
  ⟨0, _, SourceFold.zero, by omega, hS⟩

/-- A loop with an accumulator invariant `acc`: each iteration costs at most
`Tb` time and `Sb` space, accumulators have size at most `A`, and loop counters
size at most `N`. -/
theorem FoldB.of_steps {env : List V} {body : Expr F} (acc : ℕ → V)
    (n Tb Sb A N S : ℕ)
    (step : ∀ i, i < n →
      EvalB P ([.nat i, acc i] ++ env) body (acc (i + 1)) Tb Sb)
    (hacc : ∀ i, i ≤ n → V.size (acc i) ≤ A)
    (hN : n.size + 1 ≤ N)
    (hS : Sb + frameSize env + 2 * N + 2 * A + 1 ≤ S) :
    FoldB P env body 0 n (acc 0) (acc n) (n * (Tb + 1)) S := by
  have key : ∀ k, k ≤ n →
      FoldB P env body (n - k) k (acc (n - k)) (acc n) (k * (Tb + 1)) S := by
    intro k
    induction k with
    | zero =>
        intro _
        have h1 := hacc n le_rfl
        simpa using FoldB.zero (P := P) (body := body) (i := n) (acc := acc n)
          (T := 0) (S := S) (env := env) (by omega)
    | succ k ih =>
        intro hk
        have hi : n - (k + 1) < n := by omega
        have hnext : n - (k + 1) + 1 = n - k := by omega
        have hb := step _ hi
        rw [hnext] at hb
        obtain ⟨t1, sp1, h1, ht1, hsp1⟩ := hb
        obtain ⟨t2, sp2, h2, ht2, hsp2⟩ := ih (by omega)
        rw [← hnext] at h2
        have h2' : SourceFold P env body (n - (k + 1) + 1) k
            (acc (n - k)) (acc n) t2 sp2 := by
          rw [hnext] at h2 ⊢
          exact h2
        refine ⟨t1 + t2 + 1, _, SourceFold.succ h1 h2', ?_, ?_⟩
        · rw [Nat.succ_mul]
          omega
        · have hsz1 : (n - (k + 1)).size ≤ n.size := Nat.size_le_size (by omega)
          have hsz2 : (k + 1).size ≤ n.size := Nat.size_le_size hk
          have a1 := hacc n le_rfl
          have a2 := hacc (n - (k + 1)) (by omega)
          have a3 := hacc (n - k) (by omega)
          have e1 : V.size (.nat (n - (k + 1))) = (n - (k + 1)).size + 1 := by
            simp [V.size]
          have e2 : V.size (.nat (k + 1)) = (k + 1).size + 1 := by simp [V.size]
          refine max_le (by omega) (max_le ?_ (max_le hsp2 (by omega)))
          simp only [foldFrameSize, savedFrameSize, e1, e2]
          omega
  simpa using key n le_rfl

theorem EvalB.fold {env : List V} {count init body : Expr F} {n : ℕ} {acc v : V}
    {Tc Ti T Si S : ℕ} (hc : EvalB P env count (.nat n) Tc S)
    (hi : EvalB P env init acc Ti Si)
    (hf : FoldB P env body 0 n acc v T S) (hS : Si + V.size (.nat n) ≤ S) :
    EvalB P env (.fold count init body) v (Tc + Ti + T + 1) S := by
  have hfl : frameSize env + V.size v ≤ S := by
    obtain ⟨t, sp, h, _, hsp⟩ := hf
    have := h.space_lower
    omega
  obtain ⟨tc, sc, hc, htc, hsc⟩ := hc
  obtain ⟨ti, si, hi, hti, hsi⟩ := hi
  obtain ⟨t, sp, hf, ht, hsp⟩ := hf
  refine ⟨tc + ti + t + 1, _, SourceEval.fold hc hi hf, by omega, ?_⟩
  exact max_le hsc (max_le (by omega) (max_le hsp (max_le (by omega) (by omega))))

/-! ### Entry call -/

theorem size_bitsV_le (x : List Bool) : V.size (bitsV x) ≤ 2 * x.length + 2 := by
  have h : valuesSize (x.map fun b => (V.nat (if b then 1 else 0))) ≤
      2 * x.length := by
    induction x with
    | nil => simp [valuesSize]
    | cons b x ih =>
        have hb : V.size (.nat (if b then 1 else 0)) ≤ 2 := by
          cases b <;> simp [V.size]
        simp only [List.map_cons, valuesSize, List.sum_cons, List.length_cons]
          at ih ⊢
        omega
  simp only [bitsV, V.size]
  unfold valuesSize at h
  omega

/-- Evaluating the main call from an evaluation of the main body. -/
theorem EvalB.main {x : List Bool} {v : V} {T S : ℕ}
    (hb : EvalB P [bitsV x] (P.body P.main) v T S)
    (ha : P.arity P.main = 1) :
    EvalB P [] (.call P.main [.lit (bitsV x)]) v (T + 2)
      (S + V.size (bitsV x) + 1) := by
  have h0 : frameSize ([] : List V) = 0 := by simp [frameSize, valuesSize]
  have hlit : EvalB P [] (.lit (bitsV x)) (bitsV x) 1 (V.size (bitsV x)) :=
    EvalB.lit le_rfl (by omega) le_rfl
  have hargs := ListB.one hlit (by omega)
  have h1 : savedFrameSize ([] : List V) = 1 := by simp [savedFrameSize, h0]
  have := EvalB.call (f := P.main) hargs (by simpa using ha.symm) hb
    (S := S + V.size (bitsV x) + 1) (by omega) (by omega)
  exact this.mono (by omega) le_rfl

end RegisterAutomata.PSpace.Lang
