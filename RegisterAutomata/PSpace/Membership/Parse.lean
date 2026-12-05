import RegisterAutomata.PSpace.Membership.Rec
import RegisterAutomata.Encoding.IntegerBinary

/-! The decider's parser agrees with the binary codec on every encoding. -/

namespace RegisterAutomata.PSpace.Mem

open RegisterAutomata
open RegisterAutomata.PSpace
open RegisterAutomata.PSpace.Lang
open RegisterAutomata.PSpace.Lang.Lib
open RegisterAutomata.PSpace.Lang.Examples
open RegisterAutomata.BinaryCodec RegisterAutomata.IntegerBinary RegisterAutomata.WireAutomaton

variable {C : Type} {μ : C → ℕ} {D : C → Prop} {R : C → ℕ} {env : C → List V}

/-! ### Encodings of the parsed data -/

def encB (b : Bool) : V := .nat (bnat b)
def encC (c : SignedConstant) : V := .list [encB c.1, .nat c.2]
def encT (t : ℕ × ℕ × ℕ) : V := .list [.nat t.1, .nat t.2.1, .nat t.2.2]
def encG (g : WireAutomaton.Program) : V := .list (g.map encT)
def encRow (r : List WireAutomaton.Program) : V := .list (r.map encG)
def encSRow (r : List (List WireAutomaton.Program)) : V := .list (r.map encRow)
def encTable (t : Table) : V := .list (t.map encSRow)
def encBools (b : List Bool) : V := .list (b.map encB)
def encM (m : Machine) : V := .list [encT m.1, encBools m.2.1, encTable m.2.2]
def encConsts (cs : List SignedConstant) : V := .list (cs.map encC)
def encInput (p : IntegerWire) : V :=
  .list [encConsts p.1, .nat p.2.1, encM p.2.2]
def encNats (l : List ℕ) : V := .list (l.map .nat)

/-! ### Bit lists -/

theorem bitsV_eq (x : List Bool) : bitsV x = .list (x.map encB) := rfl

theorem bsize_drop (x : List Bool) (n : ℕ) :
    V.size (bitsV (x.drop n)) ≤ V.size (bitsV x) := by
  rw [bitsV_eq, bitsV_eq, List.map_drop]
  exact SB.size_drop_le _ _

theorem bsize_suffix {x y : List Bool} (h : x <:+ y) :
    V.size (bitsV x) ≤ V.size (bitsV y) := by
  obtain ⟨p, rfl⟩ := h
  simpa using bsize_drop (p ++ x) p.length

theorem blength_le (x : List Bool) : x.length ≤ V.size (bitsV x) := by
  have h := Runtime.valuesSize_ge_length (x.map encB)
  rw [bitsV_eq, sizeList]
  simp only [List.length_map] at h
  omega

theorem size_list2 (a b : V) : V.size (.list [a, b]) = 2 + a.size + b.size := by
  simp only [sizeList, sizeCons, sizeNil]
  omega

theorem size_list3 (a b c : V) :
    V.size (.list [a, b, c]) = 2 + a.size + b.size + c.size := by
  simp only [sizeList, sizeCons, sizeNil]
  omega

theorem nsize_le (k : ℕ) : V.size (.nat k) ≤ k + 1 := by
  rw [sizeNat]
  have : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

theorem mbhead {e : E} {b : C → Bool} {l : C → List Bool}
    (h : MB μ D R env e (fun a => bitsV (b a :: l a))) :
    MN μ D R env (headE e) (fun a => bnat (b a)) :=
  mhead (x := fun a => encB (b a)) (xs := fun a => (l a).map encB) h

theorem mbtail {e : E} {l : C → List Bool}
    (h : MB μ D R env e (fun a => bitsV (l a))) :
    MB μ D R env (tailE e) (fun a => bitsV (l a).tail) :=
  (mtail (xs := fun a => (l a).map encB) h).congr fun a _ => by
    rw [bitsV_eq, List.map_tail]

/-! ### The unary width prefix -/

theorem pWidth {e : E} {w : C → ℕ} {t : C → List Bool}
    (h : MB μ D R env e (fun a => bitsV (List.replicate (w a) true ++ false :: t a))) :
    MB μ D R env (c1 .width e) (fun a => .list [.nat (w a), bitsV (t a)]) := by
  have hin : Poly μ D (fun a =>
      V.size (bitsV (List.replicate (w a) true ++ false :: t a))) := h.vsize
  have hsuf : ∀ a k, k ≤ w a →
      List.replicate k true ++ false :: t a <:+
        List.replicate (w a) true ++ false :: t a := fun a k hk => by
    refine ⟨List.replicate (w a - k) true, ?_⟩
    rw [← List.append_assoc, List.replicate_append_replicate]
    congr 2
    congr 1
    omega
  have htail : ∀ a, t a <:+ List.replicate (w a) true ++ false :: t a := fun a =>
    ⟨List.replicate (w a) true ++ [false], by simp⟩
  have hw : ∀ a, w a ≤ V.size (bitsV (List.replicate (w a) true ++ false :: t a)) :=
    fun a => le_trans (by simp) (blength_le _)
  have hin2 := hin.comap (fun q : C × ℕ => q.1)
    (D' := fun q => D q.1 ∧ q.2 ≤ w q.1) fun _ h => h.1
  refine mrec (β := ℕ) .width
    (fun q => [bitsV (List.replicate q.2 true ++ false :: t q.1)])
    (fun q => .list [.nat q.2, bitsV (t q.1)])
    (fun q => D q.1 ∧ q.2 ≤ w q.1) (fun q => q.2) w (fun _ => rfl)
    (args1 h) (fun a ha => ⟨ha, le_rfl⟩) ?_ ?_ ?_ ?_
  · exact hin2.mono fun q hq => hq.2.trans (hw _)
  · refine (hin2.add (Poly.const 1)).mono fun q hq => ?_
    have := bsize_suffix (hsuf q.1 q.2 hq.2)
    simp only [frameSize, List.length_cons, List.length_nil, sizeCons, sizeNil]
    omega
  · refine ((hin2.add hin2).add (Poly.const 3)).mono fun q hq => ?_
    have h1 := bsize_suffix (htail q.1)
    have h2 := hq.2.trans (hw q.1)
    have h3 := nsize_le q.2
    rw [size_list2]
    omega
  · intro pf
    have v0 := vr (R := RR) pf 0 (w := fun q => bitsV (List.replicate q.1.2 true ++ false :: t q.1.1))
      fun _ => rfl
    have hhead : MN (Rμ μ) (RD .width μ
        (fun q => [bitsV (List.replicate q.2 true ++ false :: t q.1)])
        (fun q => .list [.nat q.2, bitsV (t q.1)]) (fun q => D q.1 ∧ q.2 ≤ w q.1)
        (fun q => q.2)) RR (Renv
          (fun q => [bitsV (List.replicate q.2 true ++ false :: t q.1)]))
        (headE (v 0)) (fun q => if q.1.2 = 0 then 0 else 1) := by
      refine (mbhead (b := fun q => decide (q.1.2 ≠ 0))
        (l := fun q => (List.replicate q.1.2 true ++ false :: t q.1.1).tail)
        (v0.congr fun q _ => ?_)).congr fun q _ => ?_
      · cases q.1.2 <;> simp [List.replicate_succ]
      · by_cases h : q.1.2 = 0 <;> simp [h]
    have hc : MP (Rμ μ) (RD .width μ
        (fun q => [bitsV (List.replicate q.2 true ++ false :: t q.1)])
        (fun q => .list [.nat q.2, bitsV (t q.1)]) (fun q => D q.1 ∧ q.2 ≤ w q.1)
        (fun q => q.2)) RR (Renv
          (fun q => [bitsV (List.replicate q.2 true ++ false :: t q.1)]))
        (isZ (headE (v 0))) (fun q => q.1.2 = 0) :=
      (misZero hhead).congr fun q _ => by by_cases h : q.1.2 = 0 <;> simp [h]
    have ht := mbtail v0
    refine (mite hc (v1 := fun q => .list [.nat q.1.2, bitsV (t q.1.1)])
      (v2 := fun q => .list [.nat q.1.2, bitsV (t q.1.1)]) ?_ ?_).congr
      fun q _ => ite_self _
    · refine (mlist2 (mN 0 (pf.restrict fun _ h => h.1))
        (res ht fun _ h => h.1)).congr fun q hq => ?_
      simp [hq.2]
    · have ht' := res ht (D' := fun q => RD .width μ _ _ _ (fun q => q.2) q ∧ ¬q.1.2 = 0)
        fun _ h => h.1
      have pres : Poly (Rμ μ)
          (fun q => RD .width μ (fun q => [bitsV (List.replicate q.2 true ++ false :: t q.1)])
            (fun q => .list [.nat q.2, bitsV (t q.1)]) (fun q => D q.1 ∧ q.2 ≤ w q.1)
            (fun q => q.2) q ∧ ¬q.1.2 = 0)
          (fun q => V.size (.list [.nat (q.1.2 - 1), bitsV (t q.1.1)])) := by
        have hin3 := hin.comap (fun q : (C × ℕ) × ℕ => q.1.1)
          (D' := fun q => RD .width μ (fun q => [bitsV (List.replicate q.2 true ++ false :: t q.1)])
            (fun q => .list [.nat q.2, bitsV (t q.1)]) (fun q => D q.1 ∧ q.2 ≤ w q.1)
            (fun q => q.2) q ∧ ¬q.1.2 = 0) fun _ h => h.1.1.1
        refine ((hin3.add hin3).add (Poly.const 3)).mono fun q hq => ?_
        have h1 := bsize_suffix (htail q.1.1)
        have h2 := hq.1.1.2.trans (hw q.1.1)
        have h3 := nsize_le (q.1.2 - 1)
        rw [size_list2]
        omega
      have hcall := mself (C := C) (β := ℕ) (μ := μ) .width
        (es := [tailE (v 0)]) (env' := Renv
          (fun q => [bitsV (List.replicate q.2 true ++ false :: t q.1)]))
        (R' := RR)
        (arg := fun q => [bitsV (List.replicate q.2 true ++ false :: t q.1)])
        (res := fun q => .list [.nat q.2, bitsV (t q.1)])
        (D2 := fun q => D q.1 ∧ q.2 ≤ w q.1) (depth := fun q => q.2)
        id (fun q => (q.1.1, q.1.2 - 1))
        (args1 (ht'.congr fun q hq => by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hq.2
          simp [hk, List.replicate_succ]))
        (fun _ => rfl) pres
        (fun q hq => ⟨hq.1.2, ⟨hq.1.1.1, by
          have := hq.1.1.2
          show q.1.2 - 1 ≤ w q.1.1
          omega⟩, le_rfl, by
          have := hq.2
          show q.1.2 - 1 < q.1.2
          omega, rfl⟩)
      refine mlet hcall fun pf2 => ?_
      have r0 := vr (R := RR) pf2 0 (w := fun q => .list [.nat (q.1.2 - 1), bitsV (t q.1.1)])
        fun _ => rfl
      refine (mlist2 (msucc (fld0 r0)) (fld1 r0)).congr fun q hq => ?_
      have := hq.2
      have e : q.1.2 - 1 + 1 = q.1.2 := by omega
      simp only [e]

/-! ### The binary payload -/

theorem bitNumber_lt (l : List Bool) : bitNumber l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitNumber]
  | cons b l ih =>
      have : bitValue b ≤ 1 := by cases b <;> simp [bitValue]
      simp only [bitNumber, List.length_cons, pow_succ]
      omega

theorem bitValue_eq (b : Bool) : bitValue b = bnat b := rfl

theorem pNum {e1 e2 : E} {b : C → List Bool} {w : C → ℕ}
    (h1 : MB μ D R env e1 (fun a => bitsV (b a))) (h2 : MN μ D R env e2 w)
    (hw : ∀ a, D a → w a ≤ (b a).length) :
    MB μ D R env (c2 .num e1 e2)
      (fun a => .list [.nat (bitNumber ((b a).take (w a))), bitsV ((b a).drop (w a))]) := by
  have hin : Poly μ D (fun a => V.size (bitsV (b a))) := h1.vsize
  have hwp : Poly μ D w := hin.mono fun a ha => (hw a ha).trans (blength_le _)
  set D2 : C × ℕ → Prop := fun q => D q.1 ∧ q.2 ≤ w q.1 with hD2
  have lift : ∀ f : C → ℕ, Poly μ D f → Poly (fun q : C × ℕ => μ q.1) D2 (fun q => f q.1) :=
    fun f h => h.comap (fun q : C × ℕ => q.1) fun _ h => h.1
  set arg : C × ℕ → List V :=
    fun q => [bitsV ((b q.1).drop (w q.1 - q.2)), .nat q.2] with harg
  set out : C × ℕ → V := fun q =>
    .list [.nat (bitNumber (((b q.1).drop (w q.1 - q.2)).take q.2)),
      bitsV ((b q.1).drop (w q.1))] with hout
  have osize : ∀ a k, D a → k ≤ w a →
      V.size (out (a, k)) ≤ w a + V.size (bitsV (b a)) + 3 := by
    intro a k _ hk
    have h3 : (bitNumber (((b a).drop (w a - k)).take k)).size ≤ w a :=
      Nat.size_le.mpr (lt_of_lt_of_le (bitNumber_lt _)
        (Nat.pow_le_pow_right (by omega) (le_trans (List.length_take_le _ _) hk)))
    have h4 := bsize_drop (b a) (w a)
    simp only [hout, size_list2, sizeNat]
    omega
  have hmain : MB μ D R env (c2 .num e1 e2) (fun a => out (a, w a)) := by
    refine mrec (β := ℕ) .num arg out D2 (fun q => q.2) w (fun _ => rfl)
      ((args2 h1 h2).ofEq fun a _ => by simp [harg]) (fun a ha => ⟨ha, le_rfl⟩)
      ?_ ?_ ?_ ?_
    · exact (lift _ hwp).mono fun q hq => hq.2
    · refine (((lift _ hin).add (lift _ hwp)).add (Poly.const 3)).mono fun q hq => ?_
      have h3 := bsize_drop (b q.1) (w q.1 - q.2)
      have h4 := nsize_le q.2
      have h5 := hq.2
      simp only [harg, frameSize, List.length_cons, List.length_nil, sizeCons, sizeNil]
      omega
    · exact (((lift _ hwp).add (lift _ hin)).add (Poly.const 3)).mono fun q hq =>
        osize _ _ hq.1 hq.2
    · intro pf
      have v0 := vr (R := RR) pf 0 (w := fun q => bitsV ((b q.1.1).drop (w q.1.1 - q.1.2)))
        fun _ => rfl
      have v1 := vr (R := RR) pf 1 (w := fun q => .nat q.1.2) fun _ => rfl
      refine (mite (misZero v1) (v1 := fun q => out q.1) (v2 := fun q => out q.1)
        ?_ ?_).congr fun q _ => ite_self _
      · refine (mlist2 (mN 0 (pf.restrict fun _ h => h.1))
          (res v0 fun _ h => h.1)).congr fun q hq => ?_
        simp [hout, hq.2, bitNumber]
      · set D' : (C × ℕ) × ℕ → Prop :=
          fun q => RD .num μ arg out D2 (fun q => q.2) q ∧ ¬q.1.2 = 0 with hD'
        have v0' := res v0 (D' := D') fun _ h => h.1
        have v1' := res v1 (D' := D') fun _ h => h.1
        have pres : Poly (Rμ μ) D' (fun q => V.size (out (q.1.1, q.1.2 - 1))) := by
          have l : ∀ f : C → ℕ, Poly μ D f → Poly (Rμ μ) D' (fun q => f q.1.1) :=
            fun f h => h.comap (fun q : (C × ℕ) × ℕ => q.1.1) fun _ h => h.1.1.1
          refine (((l _ hwp).add (l _ hin)).add (Poly.const 3)).mono fun q hq => ?_
          exact osize _ _ hq.1.1.1 (le_trans (Nat.sub_le _ _) hq.1.1.2)
        have step : ∀ q, D' q → w q.1.1 - (q.1.2 - 1) = w q.1.1 - q.1.2 + 1 := by
          intro q hq
          have h1 : q.1.2 ≤ w q.1.1 := hq.1.1.2
          have h2 := hq.2
          omega
        have hcall := mself (C := C) (β := ℕ) (μ := μ) .num
          (es := [tailE (v 0), predE (v 1)]) (env' := Renv arg) (R' := RR)
          (arg := arg) (res := out) (D2 := D2) (depth := fun q => q.2)
          id (fun q => (q.1.1, q.1.2 - 1))
          ((args2 (mbtail v0') (mpred v1')).ofEq fun q hq => by
            simp only [harg, List.tail_drop, step q hq])
          (fun _ => rfl) pres
          (fun q hq => ⟨hq.1.2, ⟨hq.1.1.1, le_trans (Nat.sub_le _ _) hq.1.1.2⟩,
            le_rfl, by
              have := hq.2
              show q.1.2 - 1 < q.1.2
              omega, rfl⟩)
        refine mlet hcall fun pf2 => ?_
        have r0 := vr (R := RR) pf2 0 (w := fun q => out (q.1.1, q.1.2 - 1)) fun _ => rfl
        have b1 := vr (R := RR) pf2 1 (w := fun q => bitsV ((b q.1.1).drop (w q.1.1 - q.1.2)))
          fun _ => rfl
        have idx : ∀ q, D' q → w q.1.1 - q.1.2 < (b q.1.1).length := by
          intro q hq
          have h1 : q.1.2 ≤ w q.1.1 := hq.1.1.2
          have h2 := hq.2
          have h3 := hw _ hq.1.1.1
          omega
        have hh : MN (Rμ μ) D' RR (fun q => out (q.1.1, q.1.2 - 1) :: arg q.1) (headE (v 1))
            (fun q => bnat ((b q.1.1).getD (w q.1.1 - q.1.2) false)) := by
          refine mbhead (b := fun q => (b q.1.1).getD (w q.1.1 - q.1.2) false)
            (l := fun q => (b q.1.1).drop (w q.1.1 - q.1.2 + 1)) (b1.congr fun q hq => ?_)
          rw [List.drop_eq_getElem_cons (idx q hq), List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (idx q hq), Option.getD_some]
        have r00 := fld0 r0
        refine (mlist2 (madd hh (madd r00 r00)) (fld1 r0)).congr fun q hq => ?_
        have h2 := hq.2
        have e : q.1.2 = q.1.2 - 1 + 1 := by omega
        have t : ((b q.1.1).drop (w q.1.1 - q.1.2)).take q.1.2 =
            (b q.1.1).getD (w q.1.1 - q.1.2) false ::
              ((b q.1.1).drop (w q.1.1 - (q.1.2 - 1))).take (q.1.2 - 1) := by
          rw [step q hq, List.drop_eq_getElem_cons (idx q hq),
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (idx q hq),
            Option.getD_some]
          conv_lhs => arg 1; rw [e]
          rw [List.take_succ_cons]
        simp only [hout, t, bitNumber, bitValue_eq]
        rw [two_mul]
  exact hmain.congr fun a _ => by simp [hout]

/-! ### Parsers -/

/-- `f` parses the codec `c`, returning `[value, rest]`. -/
def Parses {α : Type} (c : Codec α) (enc : α → V) (f : MF) : Prop :=
  ∀ {C : Type} {μ : C → ℕ} {D : C → Prop} {R : C → ℕ} {env : C → List V} {e : E}
    (x : C → α) (t : C → List Bool),
    MB μ D R env e (fun a => bitsV (c.write (x a) ++ t a)) →
    MB μ D R env (c1 f e) (fun a => .list [enc (x a), bitsV (t a)])

theorem parses_nat : Parses BinaryCodec.nat (fun n => .nat n) .pnat := by
  intro C μ D R env e x t h
  refine call1 .pnat h rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => bitsV (BinaryCodec.nat.write (x a) ++ t a))
    fun _ => rfl
  show MB μ D R _ pnatBody _
  have hw := pWidth (w := fun a => BinaryBudget.width (x a))
    (t := fun a => payload (BinaryBudget.width (x a)) (x a) ++ t a)
    (v0.congr fun a _ => by
      show bitsV (writeNat (x a) ++ t a) = _
      simp [writeNat])
  refine mlet hw fun pf2 => ?_
  have r0 := vr (R := R) pf2 0 (w := fun a => .list [.nat (BinaryBudget.width (x a)),
    bitsV (payload (BinaryBudget.width (x a)) (x a) ++ t a)]) fun _ => rfl
  refine (pNum (b := fun a => payload (BinaryBudget.width (x a)) (x a) ++ t a)
    (w := fun a => BinaryBudget.width (x a)) (fld1 r0) (fld0 r0)
    (fun a _ => by simp [payload_length])).congr fun a _ => ?_
  rw [List.take_left' (payload_length _ _), List.drop_left' (payload_length _ _),
    payload_number _ _ (BinaryBudget.lt_pow_width _)]

theorem parses_bool : Parses BinaryCodec.bool encB .pbool := by
  intro C μ D R env e x t h
  refine call1 .pbool h rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun a => bitsV (x a :: t a)) fun _ => rfl
  exact mlist2 (mbhead v0) (mbtail v0)

/-- Encoded values are at most linearly larger than their codes. -/
def Small {α : Type} (c : Codec α) (enc : α → V) : Prop :=
  ∀ x, V.size (enc x) + 8 ≤ 12 * (c.write x).length

theorem small_nat : Small BinaryCodec.nat (fun n => .nat n) := by
  intro n
  have h : n.size ≤ BinaryBudget.width n := Nat.size_le.mpr (BinaryBudget.lt_pow_width n)
  show V.size (.nat n) + 8 ≤ 12 * (writeNat n).length
  rw [sizeNat, writeNat_length]
  omega

theorem small_bool : Small BinaryCodec.bool encB := by
  intro b
  have : V.size (encB b) ≤ 2 := sizeBit b
  show _ ≤ 12 * [b].length
  simp only [List.length_cons, List.length_nil]
  omega

theorem small_list {α : Type} {c : Codec α} {enc : α → V} (h : Small c enc) :
    Small (BinaryCodec.list c) (fun l => .list (l.map enc)) := by
  intro l
  show _ ≤ 12 * (writeList c l).length
  induction l with
  | nil => simp [writeList, sizeList, sizeNil]
  | cons x l ih =>
      have := h x
      simp only [writeList, List.map_cons, sizeList, sizeCons, List.length_cons,
        List.length_append] at ih ⊢
      omega

theorem writeList_suffix {α : Type} (c : Codec α) {l x : List α} (h : l <:+ x)
    (t : List Bool) : writeList c l ++ t <:+ writeList c x ++ t := by
  obtain ⟨p, rfl⟩ := h
  induction p with
  | nil => exact List.suffix_refl _
  | cons y p ih =>
      refine ih.trans ⟨true :: c.write y, ?_⟩
      simp [writeList, List.append_assoc]

theorem parses_list {α : Type} [Inhabited α] {c : Codec α} {enc : α → V}
    {item self : MF} (hp : Parses c enc item) (hs : Small c enc)
    (hb : body self = listBody item self) (ha : arity self = 1) :
    Parses (BinaryCodec.list c) (fun l => .list (l.map enc)) self := by
  intro C μ D R env e x t h
  have h' : MB μ D R env e (fun a => bitsV (writeList c (x a) ++ t a)) := h
  have hin : Poly μ D (fun a => V.size (bitsV (writeList c (x a) ++ t a))) := h'.vsize
  set D2 : C × List α → Prop := fun q => D q.1 ∧ q.2 <:+ x q.1 with hD2
  set arg : C × List α → List V :=
    fun q => [bitsV (writeList c q.2 ++ t q.1)] with harg
  set out : C × List α → V :=
    fun q => .list [.list (q.2.map enc), bitsV (t q.1)] with hout
  have lift : ∀ f : C → ℕ, Poly μ D f →
      Poly (fun q : C × List α => μ q.1) D2 (fun q => f q.1) :=
    fun f h => h.comap (fun q : C × List α => q.1) fun _ h => h.1
  have asize : ∀ a l, l <:+ x a →
      V.size (bitsV (writeList c l ++ t a)) ≤ V.size (bitsV (writeList c (x a) ++ t a)) :=
    fun a l hl => bsize_suffix (writeList_suffix c hl _)
  have osize : ∀ a l, l <:+ x a →
      V.size (out (a, l)) ≤ 13 * V.size (bitsV (writeList c (x a) ++ t a)) + 2 := by
    intro a l hl
    have h1 := small_list hs l
    have h2 : (writeList c l).length ≤ V.size (bitsV (writeList c (x a) ++ t a)) := by
      refine le_trans ?_ ((blength_le _).trans (asize a l hl))
      simp
    have h3 : V.size (bitsV (t a)) ≤ V.size (bitsV (writeList c (x a) ++ t a)) :=
      bsize_suffix (List.suffix_append _ _)
    change V.size (.list (l.map enc)) + 8 ≤ 12 * (writeList c l).length at h1
    simp only [hout, size_list2]
    omega
  have hlen : ∀ a l, l <:+ x a → l.length ≤ V.size (bitsV (writeList c (x a) ++ t a)) := by
    intro a l hl
    refine le_trans ?_ (blength_le _)
    have := writeList_length_lower c (x a)
    have := hl.length_le
    simp only [List.length_append]
    omega
  have hmain : MB μ D R env (c1 self e) (fun a => out (a, x a)) := by
    refine mrec (β := List α) self arg out D2 (fun q => q.2.length) x
      (fun _ => ha.symm) (args1 h') (fun a ha => ⟨ha, List.suffix_refl _⟩) ?_ ?_ ?_ ?_
    · exact (lift _ hin).mono fun q hq => hlen _ _ hq.2
    · refine ((lift _ hin).add (Poly.const 1)).mono fun q hq => ?_
      have := asize _ _ hq.2
      simp only [harg, frameSize, List.length_cons, List.length_nil, sizeCons, sizeNil]
      omega
    · exact (((Poly.const 13).mul (lift _ hin)).add (Poly.const 2)).mono fun q hq =>
        osize _ _ hq.2
    · intro pf
      rw [hb]
      have v0 := vr (R := RR) pf 0 (w := fun q => bitsV (writeList c q.1.2 ++ t q.1.1)) fun _ => rfl
      have hh : MN (Rμ μ) (RD self μ arg out D2 (fun q => q.2.length)) RR (Renv arg)
          (headE (v 0)) (fun q => if q.1.2 = [] then 0 else 1) := by
        refine (mbhead (b := fun q => decide (q.1.2 ≠ []))
          (l := fun q => (writeList c q.1.2 ++ t q.1.1).tail)
          (v0.congr fun q _ => ?_)).congr fun q _ => ?_
        · cases q.1.2 <;> simp [writeList]
        · by_cases h : q.1.2 = [] <;> simp [h]
      have hc : MP (Rμ μ) (RD self μ arg out D2 (fun q => q.2.length)) RR (Renv arg)
          (isZ (headE (v 0))) (fun q => q.1.2 = []) :=
        (misZero hh).congr fun q _ => by by_cases h : q.1.2 = [] <;> simp [h]
      refine (mite hc (v1 := fun q => out q.1) (v2 := fun q => out q.1) ?_ ?_).congr
        fun q _ => ite_self _
      · refine (mlist2 (mnil (pf.restrict fun _ h => h.1))
          (res (mbtail v0) fun _ h => h.1)).congr fun q hq => ?_
        simp [hout, hq.2, writeList]
      · set D' : (C × List α) × ℕ → Prop :=
          fun q => RD self μ arg out D2 (fun q => q.2.length) q ∧ ¬q.1.2 = [] with hD'
        have split : ∀ q, D' q → q.1.2 = q.1.2.headI :: q.1.2.tail := by
          intro q hq
          have := hq.2
          cases hl : q.1.2 with
          | nil => exact absurd hl this
          | cons y l => rfl
        have v0' := res v0 (D' := D') fun _ h => h.1
        have vt : MB (Rμ μ) D' RR (Renv arg) (tailE (v 0))
            (fun q => bitsV (c.write q.1.2.headI ++
              (writeList c q.1.2.tail ++ t q.1.1))) :=
          (mbtail v0').congr fun q hq => by
            conv_lhs => rw [split q hq]
            simp [writeList, List.append_assoc]
        have hitem := hp (fun q : (C × List α) × ℕ => q.1.2.headI)
          (fun q : (C × List α) × ℕ => writeList c q.1.2.tail ++ t q.1.1) vt
        refine mlet hitem fun pf2 => ?_
        have r0 := vr (R := RR) pf2 0 (w := fun q => .list [enc q.1.2.headI,
          bitsV (writeList c q.1.2.tail ++ t q.1.1)]) fun _ => rfl
        have tsuf : ∀ q, D' q → q.1.2.tail <:+ x q.1.1 := fun q hq =>
          (List.tail_suffix _).trans hq.1.1.2
        have pres : Poly (Rμ μ) D' (fun q => V.size (out (q.1.1, q.1.2.tail))) := by
          have l : ∀ f : C → ℕ, Poly μ D f → Poly (Rμ μ) D' (fun q => f q.1.1) :=
            fun f h => h.comap (fun q : (C × List α) × ℕ => q.1.1) fun _ h => h.1.1.1
          exact (((Poly.const 13).mul (l _ hin)).add (Poly.const 2)).mono fun q hq =>
            osize _ _ (tsuf q hq)
        have hcall := mself (C := C) (β := List α) (μ := μ) self
          (es := [f1 (v 0)]) (R' := RR)
          (arg := arg) (res := out) (D2 := D2) (depth := fun q => q.2.length)
          id (fun q => (q.1.1, q.1.2.tail))
          (args1 (fld1 r0)) (fun _ => ha.symm) pres
          (fun q hq => ⟨hq.1.2, ⟨hq.1.1.1, tsuf q hq⟩, le_rfl, by
            have := hq.2
            have : q.1.2.length ≠ 0 := by simpa using this
            show q.1.2.tail.length < q.1.2.length
            simp only [List.length_tail]
            omega, rfl⟩)
        refine mlet hcall fun pf3 => ?_
        have s0 := vr (R := RR) pf3 0 (w := fun q => out (q.1.1, q.1.2.tail)) fun _ => rfl
        have s1 := vr (R := RR) pf3 1 (w := fun q => .list [enc q.1.2.headI,
          bitsV (writeList c q.1.2.tail ++ t q.1.1)]) fun _ => rfl
        refine (mlist2 (mcons (xs := fun q : (C × List α) × ℕ => q.1.2.tail.map enc)
          (fld0 s1)
          (fld0 (x := fun q : (C × List α) × ℕ => .list (q.1.2.tail.map enc))
            (xs := fun q : (C × List α) × ℕ => [bitsV (t q.1.1)]) s0))
          (fld1 (x := fun q => .list (q.1.2.tail.map enc))
            (y := fun q => bitsV (t q.1.1)) (xs := fun _ => []) s0)).congr
          fun q hq => ?_
        have e : q.1.2.map enc = enc q.1.2.headI :: q.1.2.tail.map enc := by
          conv_lhs => rw [split q hq]
          rfl
        simp only [hout, e]
  exact hmain

/-- Three consecutive fields. -/
theorem parses_seq3 {α β γ : Type} {ca : Codec α} {cb : Codec β} {cc : Codec γ}
    {ea : α → V} {eb : β → V} {ec : γ → V} {a b c f : MF}
    (ha : Parses ca ea a) (hb : Parses cb eb b) (hc : Parses cc ec c)
    (hf : body f = seq3Body a b c) (har : arity f = 1) :
    Parses (BinaryCodec.pair ca (BinaryCodec.pair cb cc))
      (fun p => .list [ea p.1, eb p.2.1, ec p.2.2]) f := by
  intro C μ D R env e x t h
  refine call1 f h har.symm.symm fun pf => ?_
  rw [hf]
  have v0 := vr (R := R) pf 0 (w := fun s => bitsV (ca.write (x s).1 ++
    (cb.write (x s).2.1 ++ (cc.write (x s).2.2 ++ t s)))) fun s => by
    simp [BinaryCodec.pair, List.append_assoc]
  refine mlet (ha (fun s => (x s).1) _ v0) fun pf1 => ?_
  have r1 := vr (R := R) pf1 0 (w := fun s => .list [ea (x s).1,
    bitsV (cb.write (x s).2.1 ++ (cc.write (x s).2.2 ++ t s))]) fun _ => rfl
  refine mlet (hb (fun s => (x s).2.1) _ (fld1 r1)) fun pf2 => ?_
  have r2 := vr (R := R) pf2 0 (w := fun s => .list [eb (x s).2.1,
    bitsV (cc.write (x s).2.2 ++ t s)]) fun _ => rfl
  refine mlet (hc (fun s => (x s).2.2) t (fld1 r2)) fun pf3 => ?_
  have s0 := vr (R := R) pf3 0 (w := fun s => .list [ec (x s).2.2, bitsV (t s)]) fun _ => rfl
  have s1 := vr (R := R) pf3 1 (w := fun s => .list [eb (x s).2.1,
    bitsV (cc.write (x s).2.2 ++ t s)]) fun _ => rfl
  have s2 := vr (R := R) pf3 2 (w := fun s => .list [ea (x s).1,
    bitsV (cb.write (x s).2.1 ++ (cc.write (x s).2.2 ++ t s))]) fun _ => rfl
  exact mlist2 (mlist3 (fld0 s2) (fld0 s1) (fld0 s0)) (fld1 s0)

theorem small_triple : Small IntegerBinary.triple encT := by
  intro p
  have h1 : V.size (.nat p.1) + 8 ≤ 12 * (BinaryCodec.nat.write p.1).length :=
    small_nat p.1
  have h2 : V.size (.nat p.2.1) + 8 ≤ 12 * (BinaryCodec.nat.write p.2.1).length :=
    small_nat p.2.1
  have h3 : V.size (.nat p.2.2) + 8 ≤ 12 * (BinaryCodec.nat.write p.2.2).length :=
    small_nat p.2.2
  change _ ≤ 12 * (BinaryCodec.nat.write p.1 ++
    (BinaryCodec.nat.write p.2.1 ++ BinaryCodec.nat.write p.2.2)).length
  simp only [encT, size_list3, List.length_append]
  omega

theorem small_constant : Small IntegerBinary.constant encC := by
  intro p
  have h1 : V.size (encB p.1) + 8 ≤ 12 * (BinaryCodec.bool.write p.1).length :=
    small_bool p.1
  have h2 : V.size (.nat p.2) + 8 ≤ 12 * (BinaryCodec.nat.write p.2).length :=
    small_nat p.2
  change _ ≤ 12 * (BinaryCodec.bool.write p.1 ++ BinaryCodec.nat.write p.2).length
  simp only [encC, size_list2, List.length_append]
  omega

theorem small_program : Small IntegerBinary.program encG := small_list small_triple
theorem small_row : Small IntegerBinary.row encRow := small_list small_program
theorem small_stateRow : Small IntegerBinary.stateRow encSRow := small_list small_row

theorem parses_triple : Parses IntegerBinary.triple encT .ptriple :=
  parses_seq3 parses_nat parses_nat parses_nat rfl rfl

theorem parses_program : Parses IntegerBinary.program encG .pprog :=
  parses_list parses_triple small_triple rfl rfl

theorem parses_row : Parses IntegerBinary.row encRow .prow :=
  parses_list (c := IntegerBinary.program) parses_program small_program rfl rfl

theorem parses_stateRow : Parses IntegerBinary.stateRow encSRow .psrow :=
  parses_list (c := IntegerBinary.row) parses_row small_row rfl rfl

theorem parses_table : Parses IntegerBinary.table encTable .ptable :=
  parses_list (c := IntegerBinary.stateRow) parses_stateRow small_stateRow rfl rfl

theorem parses_bools : Parses (BinaryCodec.list BinaryCodec.bool) encBools .pbools :=
  parses_list (c := BinaryCodec.bool) parses_bool small_bool rfl rfl

theorem parses_machine : Parses IntegerBinary.machine encM .pmachine :=
  parses_seq3 parses_triple parses_bools parses_table rfl rfl

theorem parses_constant : Parses IntegerBinary.constant encC .pconst := by
  intro C μ D R env e x t h
  refine call1 .pconst h rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun s => bitsV ((x s).1 ::
    (BinaryCodec.nat.write (x s).2 ++ t s))) fun s => by
    simp [IntegerBinary.constant, BinaryCodec.pair, BinaryCodec.bool]
  show MB μ D R _ pconstBody _
  refine mlet (parses_nat (fun s => (x s).2) t (mbtail v0)) fun pf1 => ?_
  have r0 := vr (R := R) pf1 0 (w := fun s => .list [.nat (x s).2, bitsV (t s)]) fun _ => rfl
  have b1 := vr (R := R) pf1 1 (w := fun s => bitsV ((x s).1 ::
    (BinaryCodec.nat.write (x s).2 ++ t s))) fun s => by
    simp [IntegerBinary.constant, BinaryCodec.pair, BinaryCodec.bool]
  exact mlist2 (mlist2 (x1 := fun s => encB (x s).1) (mbhead b1) (fld0 r0)) (fld1 r0)

theorem parses_constants : Parses IntegerBinary.constants encConsts .pconsts :=
  parses_list (c := IntegerBinary.constant) parses_constant small_constant rfl rfl

/-- The whole input. -/
theorem pInput {e : E} {w : C → IntegerWire}
    (h : MB μ D R env e (fun a => bitsV (IntegerBinary.encode (w a)))) :
    MB μ D R env (c1 .pinput e) (fun a => encInput (w a)) := by
  refine call1 .pinput h rfl fun pf => ?_
  have v0 := vr (R := R) pf 0 (w := fun s => bitsV (IntegerBinary.constants.write (w s).1 ++
    (BinaryCodec.nat.write (w s).2.1 ++ (IntegerBinary.machine.write (w s).2.2 ++ []))))
    fun s => by
      simp [IntegerBinary.encode, IntegerBinary.integer, BinaryCodec.pair]
  show MB μ D R _ pinputBody _
  refine mlet (parses_constants (fun s => (w s).1) _ v0) fun pf1 => ?_
  have r1 := vr (R := R) pf1 0 (w := fun s => .list [encConsts (w s).1,
    bitsV (BinaryCodec.nat.write (w s).2.1 ++
      (IntegerBinary.machine.write (w s).2.2 ++ []))]) fun _ => rfl
  refine mlet (parses_nat (fun s => (w s).2.1) _ (fld1 r1)) fun pf2 => ?_
  have r2 := vr (R := R) pf2 0 (w := fun s => .list [.nat (w s).2.1,
    bitsV (IntegerBinary.machine.write (w s).2.2 ++ [])]) fun _ => rfl
  refine mlet (parses_machine (fun s => (w s).2.2) (fun _ => []) (fld1 r2)) fun pf3 => ?_
  have s0 := vr (R := R) pf3 0 (w := fun s => .list [encM (w s).2.2, bitsV []]) fun _ => rfl
  have s1 := vr (R := R) pf3 1 (w := fun s => .list [.nat (w s).2.1,
    bitsV (IntegerBinary.machine.write (w s).2.2 ++ [])]) fun _ => rfl
  have s2 := vr (R := R) pf3 2 (w := fun s => .list [encConsts (w s).1,
    bitsV (BinaryCodec.nat.write (w s).2.1 ++
      (IntegerBinary.machine.write (w s).2.2 ++ []))]) fun _ => rfl
  exact mlist3 (fld0 s2) (fld0 s1) (fld0 s0)

end RegisterAutomata.PSpace.Mem
