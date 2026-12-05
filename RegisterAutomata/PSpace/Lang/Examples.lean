import RegisterAutomata.PSpace.Lang.Bounded

/-!
Two examples of programs in the language: list reversal is
polynomial-time computable and the palindrome language is in PSPACE.  Both are
AL programs verified with the compositional rules and passed through the
wrappers.
-/

namespace RegisterAutomata.PSpace.Lang.Examples

open RegisterAutomata.PSpace

def bitL (x : List Bool) : List V := x.map fun b => .nat (if b then 1 else 0)

theorem bitsV_eq (x : List Bool) : bitsV x = .list (bitL x) := rfl

theorem sizeList (xs : List V) : V.size (.list xs) = 2 + valuesSize xs := by
  simp [V.size, valuesSize]

theorem sizeCons (v : V) (vs : List V) :
    valuesSize (v :: vs) = V.size v + valuesSize vs := by simp [valuesSize]

theorem sizeNil : valuesSize ([] : List V) = 0 := rfl

theorem sizeZero : V.size (.nat 0) = 1 := by simp [V.size]

theorem sizeOne : V.size (.nat 1) = 2 := by simp [V.size]

theorem sizeBit (b : Bool) : V.size (.nat (if b then 1 else 0)) ≤ 2 := by
  cases b <;> simp [V.size]

theorem bitL_size (x : List Bool) : valuesSize (bitL x) ≤ 2 * x.length := by
  have h := size_bitsV_le x
  rw [bitsV_eq, sizeList] at h
  omega

theorem bitL_reverse_size (x : List Bool) :
    valuesSize (bitL x.reverse) = valuesSize (bitL x) := by
  simp [valuesSize, bitL, List.map_reverse, List.sum_reverse]

/-! ### Reversal -/

/-- `rev l acc`. -/
def revBody {F : Type} (r : F) : Expr F :=
  .ite (.op .isNil [.var 0]) (.var 1)
    (.call r [.op .tail [.var 0], .op .cons [.op .head [.var 0], .var 1]])

/-- Space bound for `k` recursive calls on data of total size `M`. -/
def revSpace (k M : ℕ) : ℕ := k * (M + 8) + 5 * M + 40

theorem revSpace_succ (k M : ℕ) : revSpace (k + 1) M = revSpace k M + (M + 8) := by
  unfold revSpace
  rw [Nat.succ_mul]
  omega

theorem revSpace_ge (k M : ℕ) : 5 * M + 40 ≤ revSpace k M := by
  unfold revSpace
  omega

theorem revSpace_le (n M K : ℕ) (h : M ≤ K) :
    revSpace n M ≤ n * (K + 8) + 5 * K + 40 := by
  unfold revSpace
  exact add_le_add (add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)) le_rfl

theorem revSpace_mono (n M K : ℕ) (h : M ≤ K) : revSpace n M ≤ revSpace n K :=
  revSpace_le n M K h

theorem rev_evalB {F : Type} [Fintype F] [DecidableEq F] (P : Program F) (r : F)
    (hbody : P.body r = revBody r) (ha : P.arity r = 2) (xs ys : List V) :
    EvalB P [.list xs, .list ys] (revBody r) (.list (xs.reverse ++ ys))
      (20 * (xs.length + 1))
      (revSpace xs.length (valuesSize xs + valuesSize ys)) := by
  induction xs generalizing ys with
  | nil =>
      have hge := revSpace_ge 0 (valuesSize ([] : List V) + valuesSize ys)
      simp only [sizeNil, Nat.zero_add] at hge
      simp only [List.length_nil, sizeNil, Nat.zero_add, List.reverse_nil,
        List.nil_append]
      have hf : frameSize [.list [], .list ys] = 6 + valuesSize ys := by
        simp [frameSize, sizeCons, sizeList, sizeNil]
        omega
      have hc : EvalB P [.list [], .list ys] (.op .isNil [.var 0]) (.nat 1) 2
          (revSpace 0 (valuesSize ys)) :=
        EvalB.op1var (v := .list []) rfl (by simp [evalOp]) le_rfl
          (by rw [hf, sizeList, sizeOne, sizeNil]; omega)
      have hy : EvalB P [.list [], .list ys] (.var 1) (.list ys) 1
          (revSpace 0 (valuesSize ys)) :=
        EvalB.var rfl le_rfl (by rw [hf]; omega) (by rw [sizeList]; omega)
      exact (EvalB.iteTrue hc hy).mono (by omega) le_rfl
  | cons a xs ih =>
      set M := valuesSize (a :: xs) + valuesSize ys with hM
      have hM' : valuesSize xs + valuesSize (a :: ys) = M := by
        rw [hM, sizeCons, sizeCons]
        omega
      have hMa : M = V.size a + valuesSize xs + valuesSize ys := by
        rw [hM, sizeCons]
      have hrec := ih (a :: ys)
      rw [hM'] at hrec
      rw [List.length_cons]
      have hsucc := revSpace_succ xs.length M
      have hge := revSpace_ge (xs.length + 1) M
      set S := revSpace (xs.length + 1) M with hS
      have hf : frameSize [.list (a :: xs), .list ys] = 6 + M := by
        simp [frameSize, sizeCons, sizeList, sizeNil, hMa]
        omega
      have hc : EvalB P [.list (a :: xs), .list ys] (.op .isNil [.var 0])
          (.nat 0) 2 S :=
        EvalB.op1var (v := .list (a :: xs)) rfl (by simp [evalOp]) le_rfl
          (by rw [hf, sizeList, sizeZero, sizeCons]; omega)
      have htl : EvalB P [.list (a :: xs), .list ys] (.op .tail [.var 0])
          (.list xs) 2 S :=
        EvalB.op1var (v := .list (a :: xs)) rfl (by simp [evalOp]) le_rfl
          (by rw [hf, sizeList, sizeList, sizeCons]; omega)
      have hhd : EvalB P [.list (a :: xs), .list ys] (.op .head [.var 0])
          a 2 (3 * M + 12) :=
        EvalB.op1var (v := .list (a :: xs)) rfl (by simp [evalOp]) le_rfl
          (by rw [hf, sizeList, sizeCons]; omega)
      have hv1 : EvalB P [.list (a :: xs), .list ys] (.var 1) (.list ys) 1
          (frameSize [.list (a :: xs), .list ys] + V.size (.list ys)) :=
        EvalB.var rfl le_rfl (by omega) (by omega)
      have hcons : EvalB P [.list (a :: xs), .list ys]
          (.op .cons [.op .head [.var 0], .var 1]) (.list (a :: ys)) (2 + 1 + 1)
          (3 * M + 12) :=
        EvalB.op
          (ListB.two hhd hv1 (by rw [hf, sizeList]; omega)
            (by rw [hf, sizeList]; omega))
          (by simp [evalOp])
          (by rw [hf]; simp only [sizeCons, sizeList, sizeNil]; omega)
      have hargs : ListB P [.list (a :: xs), .list ys]
          [.op .tail [.var 0], .op .cons [.op .head [.var 0], .var 1]]
          [.list xs, .list (a :: ys)] (2 + (2 + 1 + 1)) S :=
        ListB.two htl hcons (by rw [sizeList]; omega)
          (by rw [hf, sizeList, sizeList, sizeCons]; omega)
      have hcall : EvalB P [.list (a :: xs), .list ys]
          (.call r [.op .tail [.var 0], .op .cons [.op .head [.var 0], .var 1]])
          (.list (xs.reverse ++ a :: ys))
          (2 + (2 + 1 + 1) + 20 * (xs.length + 1) + 1) S :=
        EvalB.call (f := r) hargs (by simp [ha])
          (by rw [hbody]; exact hrec) le_rfl
          (by simp only [savedFrameSize, hf]; omega)
      have hrev : (a :: xs).reverse ++ ys = xs.reverse ++ a :: ys := by simp
      rw [hrev]
      exact (EvalB.iteFalse hc hcall).mono (by omega) le_rfl

/-! ### List equality on bit lists -/

def eqBody {F : Type} (e : F) : Expr F :=
  .ite (.op .isNil [.var 0]) (.op .isNil [.var 1])
    (.ite (.op .isNil [.var 1]) (.lit (.nat 0))
      (.ite
        (.ite (.op .head [.var 0]) (.op .head [.var 1])
          (.op .isZero [.op .head [.var 1]]))
        (.call e [.op .tail [.var 0], .op .tail [.var 1]])
        (.lit (.nat 0))))

theorem eq_evalB {F : Type} [Fintype F] [DecidableEq F] (P : Program F) (e : F)
    (hbody : P.body e = eqBody e) (ha : P.arity e = 2) (as bs : List Bool) :
    EvalB P [.list (bitL as), .list (bitL bs)] (eqBody e)
      (.nat (if as = bs then 1 else 0)) (30 * (as.length + 1))
      (revSpace as.length (valuesSize (bitL as) + valuesSize (bitL bs))) := by
  induction as generalizing bs with
  | nil =>
      have e0 : bitL [] = [] := rfl
      rw [e0]
      set M := valuesSize ([] : List V) + valuesSize (bitL bs) with hM
      have hMb : M = valuesSize (bitL bs) := by simp [hM, sizeNil]
      have hge := revSpace_ge 0 M
      rw [List.length_nil]
      set S := revSpace 0 M with hS
      have hf : frameSize [.list [], .list (bitL bs)] = 6 + M := by
        simp [frameSize, sizeCons, sizeList, sizeNil, hMb]
        omega
      have hc : EvalB P [.list [], .list (bitL bs)] (.op .isNil [.var 0])
          (.nat 1) 2 S :=
        EvalB.op1var (v := .list []) rfl (by simp [evalOp]) le_rfl
          (by rw [hf, sizeList, sizeOne, sizeNil]; omega)
      have hres : evalOp .isNil [.list (bitL bs)] =
          some (.nat (if ([] : List Bool) = bs then 1 else 0)) := by
        cases bs <;> simp [evalOp, bitL]
      have hsz : V.size (.nat (if ([] : List Bool) = bs then 1 else 0)) ≤ 2 := by
        split <;> simp [V.size]
      have hy : EvalB P [.list [], .list (bitL bs)] (.op .isNil [.var 1])
          (.nat (if ([] : List Bool) = bs then 1 else 0)) 2 S :=
        EvalB.op1var (v := .list (bitL bs)) rfl hres le_rfl
          (by rw [hf, sizeList]; omega)
      exact (EvalB.iteTrue hc hy).mono (by omega) le_rfl
  | cons a as ih =>
      have ea : bitL (a :: as) = .nat (if a then 1 else 0) :: bitL as := rfl
      cases bs with
      | nil =>
          have e0 : bitL [] = [] := rfl
          rw [e0, ea]
          set va : V := .nat (if a then 1 else 0) with hva
          set M := valuesSize (va :: bitL as) + valuesSize ([] : List V) with hM
          have hMa : M = V.size va + valuesSize (bitL as) := by
            simp [hM, sizeCons, sizeNil]
          have hge := revSpace_ge (as.length + 1) M
          rw [List.length_cons]
          set S := revSpace (as.length + 1) M with hS
          have hf : frameSize [.list (va :: bitL as), .list []] = 6 + M := by
            simp [frameSize, sizeCons, sizeList, sizeNil, hMa]
            omega
          have hc0 : EvalB P [.list (va :: bitL as), .list []]
              (.op .isNil [.var 0]) (.nat 0) 2 S :=
            EvalB.op1var (v := .list (va :: bitL as)) rfl (by simp [evalOp]) le_rfl
              (by rw [hf, sizeList, sizeZero, sizeCons]; omega)
          have hc1 : EvalB P [.list (va :: bitL as), .list []]
              (.op .isNil [.var 1]) (.nat 1) 2 S :=
            EvalB.op1var (v := .list []) rfl (by simp [evalOp]) le_rfl
              (by rw [hf, sizeList, sizeOne, sizeNil]; omega)
          have hz : EvalB P [.list (va :: bitL as), .list []] (.lit (.nat 0))
              (.nat 0) 1 S :=
            EvalB.lit le_rfl (by rw [hf]; omega) (by rw [sizeZero]; omega)
          have hif : (if a :: as = ([] : List Bool) then 1 else 0) = 0 := by simp
          rw [hif]
          exact (EvalB.iteFalse hc0 (EvalB.iteTrue hc1 hz)).mono (by omega) le_rfl
      | cons b bs =>
          have eb : bitL (b :: bs) = .nat (if b then 1 else 0) :: bitL bs := rfl
          rw [ea, eb]
          set va : V := .nat (if a then 1 else 0) with hva
          set vb : V := .nat (if b then 1 else 0) with hvb
          have sa : V.size va ≤ 2 := sizeBit a
          have sb : V.size vb ≤ 2 := sizeBit b
          set M := valuesSize (va :: bitL as) + valuesSize (vb :: bitL bs) with hM
          have hMa : M = V.size va + valuesSize (bitL as) +
              (V.size vb + valuesSize (bitL bs)) := by
            rw [hM, sizeCons, sizeCons]
          have hge := revSpace_ge (as.length + 1) M
          have hsucc := revSpace_succ as.length M
          rw [List.length_cons]
          set S := revSpace (as.length + 1) M with hS
          set env : List V := [.list (va :: bitL as), .list (vb :: bitL bs)]
            with henv
          have hf : frameSize env = 6 + M := by
            simp [henv, frameSize, sizeCons, sizeList, sizeNil, hMa]
            omega
          have hc0 : EvalB P env (.op .isNil [.var 0]) (.nat 0) 2 S :=
            EvalB.op1var (v := .list (va :: bitL as)) rfl (by simp [evalOp]) le_rfl
              (by rw [hf, sizeList, sizeZero, sizeCons]; omega)
          have hc1 : EvalB P env (.op .isNil [.var 1]) (.nat 0) 2 S :=
            EvalB.op1var (v := .list (vb :: bitL bs)) rfl (by simp [evalOp]) le_rfl
              (by rw [hf, sizeList, sizeZero, sizeCons]; omega)
          have hh0 : EvalB P env (.op .head [.var 0]) va 2 S :=
            EvalB.op1var (v := .list (va :: bitL as)) rfl (by simp [evalOp]) le_rfl
              (by rw [hf, sizeList, sizeCons]; omega)
          have hh1 : EvalB P env (.op .head [.var 1]) vb 2 S :=
            EvalB.op1var (v := .list (vb :: bitL bs)) rfl (by simp [evalOp]) le_rfl
              (by rw [hf, sizeList, sizeCons]; omega)
          have hbit : EvalB P env
              (.ite (.op .head [.var 0]) (.op .head [.var 1])
                (.op .isZero [.op .head [.var 1]]))
              (.nat (if a = b then 1 else 0)) 6 S := by
            cases a with
            | true =>
                have hv : (.nat (if true = b then 1 else 0) : V) = vb := by
                  rw [hvb]
                  cases b <;> simp
                have h0 : EvalB P env (.op .head [.var 0]) (.nat 1) 2 S := by
                  simpa [hva] using hh0
                rw [hv]
                exact (EvalB.iteTrue h0 hh1).mono (by omega) le_rfl
            | false =>
                have h0 : EvalB P env (.op .head [.var 0]) (.nat 0) 2 S := by
                  simpa [hva] using hh0
                have hop : evalOp .isZero [vb] =
                    some (.nat (if false = b then 1 else 0)) := by
                  rw [hvb]
                  cases b <;> simp [evalOp]
                have hsz : V.size (.nat (if false = b then 1 else 0)) ≤ 2 := by
                  split <;> simp [V.size]
                have hz : EvalB P env (.op .isZero [.op .head [.var 1]])
                    (.nat (if false = b then 1 else 0)) (2 + 1) S :=
                  EvalB.op (ListB.one hh1 (by rw [hf]; omega)) hop
                    (by rw [hf, sizeCons, sizeNil]; omega)
                exact (EvalB.iteFalse h0 hz).mono (by omega) le_rfl
          by_cases hab : a = b
          · have hbit1 : EvalB P env
                (.ite (.op .head [.var 0]) (.op .head [.var 1])
                  (.op .isZero [.op .head [.var 1]])) (.nat 1) 6 S := by
              simpa [hab] using hbit
            have htl0 : EvalB P env (.op .tail [.var 0]) (.list (bitL as)) 2 S :=
              EvalB.op1var (v := .list (va :: bitL as)) rfl (by simp [evalOp]) le_rfl
                (by rw [hf, sizeList, sizeList, sizeCons]; omega)
            have htl1 : EvalB P env (.op .tail [.var 1]) (.list (bitL bs)) 2
                (3 * M + 12) :=
              EvalB.op1var (v := .list (vb :: bitL bs)) rfl (by simp [evalOp]) le_rfl
                (by rw [hf, sizeList, sizeList, sizeCons]; omega)
            have hargs : ListB P env [.op .tail [.var 0], .op .tail [.var 1]]
                [.list (bitL as), .list (bitL bs)] (2 + 2) S :=
              ListB.two htl0 htl1 (by rw [sizeList]; omega)
                (by rw [hf, sizeList, sizeList]; omega)
            have hrec : EvalB P [.list (bitL as), .list (bitL bs)] (eqBody e)
                (.nat (if as = bs then 1 else 0)) (30 * (as.length + 1))
                (revSpace as.length M) :=
              (ih bs).mono le_rfl (revSpace_mono _ _ _ (by omega))
            have hcall : EvalB P env
                (.call e [.op .tail [.var 0], .op .tail [.var 1]])
                (.nat (if as = bs then 1 else 0))
                (2 + 2 + 30 * (as.length + 1) + 1) S :=
              EvalB.call (f := e) hargs (by simp [ha])
                (by rw [hbody]; exact hrec) le_rfl
                (by simp only [savedFrameSize, hf]; omega)
            have hif : (if a :: as = b :: bs then 1 else 0) =
                (if as = bs then 1 else 0) := by simp [hab]
            rw [hif]
            exact (EvalB.iteFalse hc0 (EvalB.iteFalse hc1
              (EvalB.iteTrue hbit1 hcall))).mono (by omega) le_rfl
          · have hbit0 : EvalB P env
                (.ite (.op .head [.var 0]) (.op .head [.var 1])
                  (.op .isZero [.op .head [.var 1]])) (.nat 0) 6 S := by
              simpa [hab] using hbit
            have hz : EvalB P env (.lit (.nat 0)) (.nat 0) 1 S :=
              EvalB.lit le_rfl (by rw [hf]; omega) (by rw [sizeZero]; omega)
            have hif : (if a :: as = b :: bs then 1 else 0) = 0 := by simp [hab]
            rw [hif]
            exact (EvalB.iteFalse hc0 (EvalB.iteFalse hc1
              (EvalB.iteFalse hbit0 hz))).mono (by omega) le_rfl

/-! ### `PolyTimeComputable List.reverse` -/

def reverseAL : Program Bool where
  arity f := if f then 2 else 1
  body f := if f then revBody true else .call true [.var 0, .op .nil []]
  main := false

theorem reverseAL_allowed : Runtime.AllowedProgram reverseAL := by
  apply Runtime.allowedProgram_of_bodies
  intro f
  cases f <;>
    simp [reverseAL, revBody, Runtime.AllowedExpr, Runtime.AllowedExprs,
      Runtime.AllowedOp]

/-- The call `rev x []` made from an environment holding only the input. -/
theorem revCall_evalB {F : Type} [Fintype F] [DecidableEq F] (P : Program F)
    (r : F) (hbody : P.body r = revBody r) (ha : P.arity r = 2) (x : List Bool) :
    EvalB P [bitsV x] (.call r [.var 0, .op .nil []]) (bitsV x.reverse)
      (20 * x.length + 23)
      (revSpace x.length (valuesSize (bitL x)) + 2 * valuesSize (bitL x) + 20) := by
  set M := valuesSize (bitL x) with hM
  set S := revSpace x.length M + 2 * M + 20 with hS
  have hf : frameSize [bitsV x] = 3 + M := by
    simp [frameSize, bitsV_eq, sizeCons, sizeList, sizeNil, hM]
    omega
  have hv : EvalB P [bitsV x] (.var 0) (.list (bitL x)) 1 S :=
    EvalB.var rfl le_rfl (by rw [hf]; omega) (by rw [sizeList]; omega)
  have hnil : EvalB P [bitsV x] (.op .nil []) (.list []) (0 + 1)
      (frameSize [bitsV x] + 5) :=
    EvalB.op (ListB.nil (by omega)) (by simp [evalOp])
      (by rw [sizeNil, sizeList, sizeNil]; omega)
  have hargs : ListB P [bitsV x] [.var 0, .op .nil []]
      [.list (bitL x), .list []] (1 + (0 + 1)) S :=
    ListB.two hv hnil (by rw [hf, sizeList]; omega)
      (by rw [hf, sizeList, sizeList, sizeNil]; omega)
  have hrec := rev_evalB P r hbody ha (bitL x) []
  have hlen : (bitL x).length = x.length := by simp [bitL]
  rw [hlen, sizeNil, Nat.add_zero, ← hM] at hrec
  have hval : (.list ((bitL x).reverse ++ []) : V) = bitsV x.reverse := by
    simp [bitsV_eq, bitL, List.map_reverse]
  rw [hval] at hrec
  have hsv : savedFrameSize [bitsV x] = 4 + M := by
    unfold savedFrameSize
    rw [hf]
    omega
  have hcall := EvalB.call (f := r) (S := S) (S' := revSpace x.length M) hargs
    (by simp [ha]) (by rw [hbody]; exact hrec) le_rfl (by rw [hsv, hS]; omega)
  exact hcall.mono (by omega) le_rfl

theorem reverse_polyTime : PolyTimeComputable List.reverse := by
  apply polyTime_of_al reverseAL
    (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 24 * Polynomial.X +
      Polynomial.C 100) List.reverse
  intro x
  have hb : EvalB reverseAL [bitsV x] (reverseAL.body reverseAL.main)
      (bitsV x.reverse) (20 * x.length + 23)
      (revSpace x.length (valuesSize (bitL x)) + 2 * valuesSize (bitL x) + 20) :=
    revCall_evalB reverseAL true rfl rfl x
  have hmain := EvalB.main hb rfl
  obtain ⟨t, sp, h, ht, hsp⟩ := hmain
  have hM := bitL_size x
  have hr := revSpace_le x.length (valuesSize (bitL x)) (2 * x.length) hM
  have hsz := size_bitsV_le x
  have hev : (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 24 * Polynomial.X +
      Polynomial.C 100 : Polynomial ℕ).eval x.length =
      2 * x.length ^ 2 + 24 * x.length + 100 := by
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
  have hsq : x.length * (2 * x.length + 8) = 2 * x.length ^ 2 + 8 * x.length := by
    ring
  refine ⟨t, sp, ⟨reverseAL_allowed, h⟩, ?_, ?_⟩
  · rw [hev]
    omega
  · rw [hev]
    omega

/-! ### The palindrome language is in PSPACE -/

def palindromeAL : Program (Fin 3) where
  arity f := if f = 0 then 1 else 2
  body f :=
    if f = 0 then
      .op .cons [.call 2 [.var 0, .call 1 [.var 0, .op .nil []]], .op .nil []]
    else if f = 1 then revBody 1 else eqBody 2
  main := 0

theorem palindromeAL_allowed : Runtime.AllowedProgram palindromeAL := by
  apply Runtime.allowedProgram_of_bodies
  intro f
  fin_cases f <;>
    simp [palindromeAL, revBody, eqBody, Runtime.AllowedExpr,
      Runtime.AllowedExprs, Runtime.AllowedOp]

theorem palindrome_body (x : List Bool) :
    EvalB palindromeAL [bitsV x] (palindromeAL.body palindromeAL.main)
      (bitsV [decide (x = x.reverse)]) (50 * x.length + 57)
      (revSpace x.length (valuesSize (bitL x)) +
        revSpace x.length (valuesSize (bitL x) + valuesSize (bitL x)) +
        6 * valuesSize (bitL x) + 60) := by
  set M := valuesSize (bitL x) with hM
  set S := revSpace x.length M + revSpace x.length (M + M) + 6 * M + 60 with hS
  have hf : frameSize [bitsV x] = 3 + M := by
    simp [frameSize, bitsV_eq, sizeCons, sizeList, sizeNil, hM]
    omega
  have hrev := revCall_evalB palindromeAL 1 rfl rfl x
  rw [← hM] at hrev
  have hv : EvalB palindromeAL [bitsV x] (.var 0) (.list (bitL x)) 1 S :=
    EvalB.var rfl le_rfl (by rw [hf]; omega) (by rw [sizeList]; omega)
  have hrsize : V.size (bitsV x.reverse) = 2 + M := by
    rw [bitsV_eq, sizeList, bitL_reverse_size]
  have hargs : ListB palindromeAL [bitsV x]
      [.var 0, .call 1 [.var 0, .op .nil []]]
      [.list (bitL x), bitsV x.reverse] (1 + (20 * x.length + 23)) S :=
    ListB.two hv hrev (by rw [sizeList]; omega)
      (by rw [hf, hrsize, sizeList]; omega)
  have heq := eq_evalB palindromeAL 2 rfl rfl x x.reverse
  rw [bitL_reverse_size, ← hM] at heq
  set r : ℕ := if x = x.reverse then 1 else 0 with hr
  have hrs : V.size (.nat r) ≤ 2 := by
    rw [hr]
    split <;> simp [V.size]
  have hcall : EvalB palindromeAL [bitsV x]
      (.call 2 [.var 0, .call 1 [.var 0, .op .nil []]]) (.nat r)
      (1 + (20 * x.length + 23) + 30 * (x.length + 1) + 1) S :=
    EvalB.call (f := (2 : Fin 3)) hargs (by simp [palindromeAL])
      (show EvalB palindromeAL [.list (bitL x), bitsV x.reverse]
        (palindromeAL.body 2) (.nat r) (30 * (x.length + 1))
        (revSpace x.length (M + M)) from heq)
      le_rfl (by
        have hsv : savedFrameSize [bitsV x] = 4 + M := by
          unfold savedFrameSize
          rw [hf]
          omega
        rw [hsv, hS]
        omega)
  have hnil : EvalB palindromeAL [bitsV x] (.op .nil []) (.list []) (0 + 1)
      (frameSize [bitsV x] + 5) :=
    EvalB.op (ListB.nil (by omega)) (by simp [evalOp])
      (by rw [sizeNil, sizeList, sizeNil]; omega)
  have hpair : ListB palindromeAL [bitsV x]
      [.call 2 [.var 0, .call 1 [.var 0, .op .nil []]], .op .nil []]
      [.nat r, .list []]
      ((1 + (20 * x.length + 23) + 30 * (x.length + 1) + 1) + (0 + 1)) S :=
    ListB.two hcall hnil (by rw [hf]; omega)
      (by rw [hf, sizeList, sizeNil]; omega)
  have hval : (.list [.nat r] : V) = bitsV [decide (x = x.reverse)] := by
    rw [hr, bitsV_eq]
    simp [bitL]
  have hfin : EvalB palindromeAL [bitsV x]
      (.op .cons [.call 2 [.var 0, .call 1 [.var 0, .op .nil []]], .op .nil []])
      (.list [.nat r])
      ((1 + (20 * x.length + 23) + 30 * (x.length + 1) + 1) + (0 + 1) + 1) S :=
    EvalB.op hpair (by simp [evalOp])
      (by rw [hf]; simp only [sizeCons, sizeList, sizeNil]; omega)
  rw [hval] at hfin
  exact hfin.mono (by omega) le_rfl

theorem palindrome_inPSPACE :
    InPSPACE (fun _ => True) (fun x => x = x.reverse) := by
  apply inPSPACE_of_al palindromeAL
    (Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 60 * Polynomial.X +
      Polynomial.C 200)
  intro x _
  have hmain := EvalB.main (palindrome_body x) rfl
  obtain ⟨t, sp, h, _, hsp⟩ := hmain
  refine ⟨decide (x = x.reverse), t, sp, by simp, ⟨palindromeAL_allowed, h⟩, ?_⟩
  have hM := bitL_size x
  have hr := revSpace_le x.length (valuesSize (bitL x)) (2 * x.length) hM
  have hr2 := revSpace_le x.length
    (valuesSize (bitL x) + valuesSize (bitL x)) (4 * x.length) (by omega)
  have hsz := size_bitsV_le x
  have hev : (Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 60 * Polynomial.X +
      Polynomial.C 200 : Polynomial ℕ).eval x.length =
      6 * x.length ^ 2 + 60 * x.length + 200 := by
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
  have s1 : x.length * (2 * x.length + 8) = 2 * x.length ^ 2 + 8 * x.length := by
    ring
  have s2 : x.length * (4 * x.length + 8) = 4 * x.length ^ 2 + 8 * x.length := by
    ring
  rw [hev]
  omega

end RegisterAutomata.PSpace.Lang.Examples
