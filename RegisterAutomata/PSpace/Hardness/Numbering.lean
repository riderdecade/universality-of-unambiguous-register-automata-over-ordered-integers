import RegisterAutomata.PSpace.Hardness.Bits

/-!
Numeric facts used by the encoder: the numbers of controls and registers, how to
read a control back from its number, and the byte layout of guard programs.
-/

namespace RegisterAutomata.PSpace.Hard.Numbering

open Turing
open scoped Classical
open RegisterAutomata.PSpace.Hard.Automaton

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (tm : FinTM2)

abbrev K : ℕ := Fintype.card tm.K
abbrev S : ℕ := Fintype.card tm.σ
abbrev L : ℕ := Fintype.card tm.Λ

theorem S_pos : 0 < S tm := by
  have : Nonempty tm.σ := ⟨tm.initialState⟩
  exact Fintype.card_pos

/-- Number of height vectors. -/
abbrev H (P : ℕ) : ℕ := (P + 1) ^ K tm

theorem H_pos (P : ℕ) : 0 < H tm P := Nat.pow_pos (by omega)

/-- Index of an optional label: `none` is zero. -/
def labelIndex : Option tm.Λ → ℕ
  | none => 0
  | some l => (labelEquiv tm l).val + 1

def heightCode {P : ℕ} (h : ∀ _k : tm.K, Fin (P + 1)) : ℕ :=
  ∑ i : Fin (K tm), (h ((kEquiv tm).symm i)).val * (P + 1) ^ i.val

theorem heightEquiv_val {P : ℕ} (h : ∀ _k : tm.K, Fin (P + 1)) :
    (heightEquiv tm P h).val = heightCode tm h := by
  simp only [heightEquiv, Equiv.trans_apply, finFunctionFinEquiv_apply]
  rfl

theorem heightCode_lt {P : ℕ} (h : ∀ _k : tm.K, Fin (P + 1)) :
    heightCode tm h < H tm P := by
  rw [← heightEquiv_val]
  exact (heightEquiv tm P h).isLt

theorem heightCode_digit {P : ℕ} (h : ∀ _k : tm.K, Fin (P + 1))
    (i : Fin (K tm)) :
    heightCode tm h / (P + 1) ^ i.val % (P + 1) =
      (h ((kEquiv tm).symm i)).val := by
  rw [← heightEquiv_val]
  have e := finFunctionFinEquiv.symm_apply_apply
    (fun j : Fin (K tm) => h ((kEquiv tm).symm j))
  have e' := congrFun e i
  have v := congrArg Fin.val e'
  rw [finFunctionFinEquiv_symm_apply_val] at v
  exact v

theorem optionIndex_val (l : Option tm.Λ) :
    (((Equiv.optionCongr (labelEquiv tm)).trans (finSuccEquiv _).symm) l).val =
      labelIndex tm l := by
  cases l <;> simp [labelIndex]

def simCode (P : ℕ) (l : Option tm.Λ) (v : tm.σ)
    (h : ∀ _k : tm.K, Fin (P + 1)) : ℕ :=
  3 + (heightCode tm h + H tm P * ((varEquiv tm v).val + S tm * labelIndex tm l))

theorem controlEquiv_sim {P : ℕ} (l : Option tm.Λ) (v : tm.σ)
    (h : ∀ _k : tm.K, Fin (P + 1)) :
    (controlEquiv tm P (.sim l v h)).val = simCode tm P l v h := by
  unfold simCode
  rw [← heightEquiv_val, ← optionIndex_val]
  rfl

theorem controlEquiv_start (P : ℕ) : (controlEquiv tm P .start).val = 0 := rfl
theorem controlEquiv_accept (P : ℕ) : (controlEquiv tm P .accept).val = 1 := rfl
theorem controlEquiv_reject (P : ℕ) : (controlEquiv tm P .reject).val = 2 := rfl

theorem control_eq_iff {P : ℕ} (c : Control tm P) (t : Fin (ControlCount tm P)) :
    (controlEquiv tm P).symm t = c ↔ t.val = (controlEquiv tm P c).val := by
  rw [Equiv.symm_apply_eq, Fin.ext_iff]

/-- The count of controls, in the shape the encoder computes it. -/
theorem controlCount_eq (P : ℕ) :
    ControlCount tm P = 3 + ((L tm + 1) * S tm) * H tm P := rfl

/-- Reading a simulating control back from its number. -/
theorem decode_sim {P : ℕ} (s : Fin (ControlCount tm P)) (hs : 3 ≤ s.val) :
    ∃ (l : Option tm.Λ) (v : tm.σ) (h : ∀ _k : tm.K, Fin (P + 1)),
      (controlEquiv tm P).symm s = .sim l v h ∧
      (s.val - 3) % H tm P = heightCode tm h ∧
      (s.val - 3) / H tm P % S tm = (varEquiv tm v).val ∧
      (s.val - 3) / H tm P / S tm = labelIndex tm l := by
  have hr : controlEquiv tm P ((controlEquiv tm P).symm s) = s :=
    Equiv.apply_symm_apply _ _
  cases hc : (controlEquiv tm P).symm s with
  | start =>
      rw [hc] at hr
      have := congrArg Fin.val hr
      rw [controlEquiv_start] at this
      omega
  | accept =>
      rw [hc] at hr
      have := congrArg Fin.val hr
      rw [controlEquiv_accept] at this
      omega
  | reject =>
      rw [hc] at hr
      have := congrArg Fin.val hr
      rw [controlEquiv_reject] at this
      omega
  | sim l v h =>
      rw [hc] at hr
      have e := congrArg Fin.val hr
      rw [controlEquiv_sim] at e
      unfold simCode at e
      have e' : s.val - 3 = heightCode tm h +
          H tm P * ((varEquiv tm v).val + S tm * labelIndex tm l) := by omega
      have hh := heightCode_lt tm h
      have hv := (varEquiv tm v).isLt
      have d : (s.val - 3) / H tm P =
          (varEquiv tm v).val + S tm * labelIndex tm l := by
        rw [e', Nat.add_mul_div_left _ _ (H_pos tm P), Nat.div_eq_of_lt hh,
          Nat.zero_add]
      refine ⟨l, v, h, rfl, ?_, ?_, ?_⟩
      · rw [e', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh]
      · rw [d, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
      · rw [d, Nat.add_mul_div_left _ _ (S_pos tm), Nat.div_eq_of_lt hv,
          Nat.zero_add]

theorem registerIndex_val {P : ℕ} (k : tm.K) (j : Fin P)
    [∀ k, Fintype (tm.Γ k)] :
    (registerIndex tm k j).val = j.val + P * (kEquiv tm k).val := rfl

/-! ### Lists indexed by pairs -/

theorem range_mul (a P : ℕ) :
    List.range (a * P) =
      (List.range a).flatMap fun k => (List.range P).map fun j => j + P * k := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [Nat.add_mul, one_mul, List.range_add, ih, List.range_succ,
        List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      congr 1
      exact List.map_congr_left fun j _ => by rw [Nat.mul_comm a P, Nat.add_comm]

theorem ofFn_eq_map_range {α : Type} (n : ℕ) (f : Fin n → α) (g : ℕ → α)
    (h : ∀ i : Fin n, f i = g i.val) : List.ofFn f = (List.range n).map g := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  exact h ⟨i, by simpa using h1⟩

/-! ### Guard programs -/

abbrev I := PostfixGuard.Instruction

def insBits (code : List I) : List Bool :=
  code.flatMap fun i => true :: IntegerBinary.triple.write i

theorem insBits_nil : insBits [] = [] := rfl

theorem insBits_append (a b : List I) : insBits (a ++ b) = insBits a ++ insBits b := by
  simp [insBits]

theorem insBits_flatten (l : List (List I)) :
    insBits l.flatten = l.flatMap insBits := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [insBits_append, ih]

theorem writeList_eq {α : Type} (c : BinaryCodec.Codec α) (l : List α) :
    (BinaryCodec.list c).write l =
      (l.flatMap fun x => true :: c.write x) ++ [false] := by
  change BinaryCodec.writeList c l = _
  induction l with
  | nil => rfl
  | cons x l ih => simp [BinaryCodec.writeList, ih]

theorem program_write (code : List I) :
    IntegerBinary.program.write code = insBits code ++ [false] :=
  writeList_eq _ _

def falseCode : List I := [(0, 0, 0), (3, 0, 0)]

/-- Postfix code of a conjunction of the given codes. -/
def allCode (cs : List (List I)) : List I :=
  cs.flatten ++ [(0, 0, 0)] ++ List.replicate cs.length (4, 0, 0)

def anyCode (cs : List (List I)) : List I :=
  allCode (cs.map fun c => c ++ [(3, 0, 0)]) ++ [(3, 0, 0)]

variable {k c : ℕ}

abbrev code (g : Guard k c) : List I :=
  PostfixGuard.compile PostfixGuard.slots g

theorem code_false : code (falseGuard : Guard k c) = falseCode := rfl

theorem code_conj (g h : Guard k c) :
    code (.conj g h) = code g ++ code h ++ [(4, 0, 0)] := rfl

theorem code_neg (g : Guard k c) : code (.neg g) = code g ++ [(3, 0, 0)] := rfl

theorem code_all (gs : List (Guard k c)) :
    code (all gs) = allCode (gs.map code) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      rw [all, code_conj, ih]
      simp [allCode, List.replicate_succ', List.append_assoc]

theorem code_any (gs : List (Guard k c)) :
    code (any gs) = anyCode (gs.map code) := by
  rw [any, code_neg, code_all]
  simp only [anyCode, List.map_map]
  rfl

/-- Bits of a conjunction indexed by `Fin n`, with the pieces given by a
function of the numeric index. -/
theorem insBits_all_ofFn {n : ℕ} (g : Fin n → Guard k c) (f : ℕ → List I)
    (h : ∀ i : Fin n, code (g i) = f i.val) :
    insBits (code (all (List.ofFn g))) =
      ((List.range n).flatMap fun i => insBits (f i)) ++ insBits [(0, 0, 0)] ++
        (List.range n).flatMap fun _ => insBits [(4, 0, 0)] := by
  have e : (List.ofFn g).map code = (List.range n).map f := by
    rw [List.map_ofFn]
    exact ofFn_eq_map_range n _ f h
  rw [code_all, e]
  simp only [allCode, insBits_append, insBits_flatten, List.flatMap_map,
    List.length_map, List.length_range]
  congr 1
  have : ∀ m : ℕ, insBits (List.replicate m (4, 0, 0)) =
      (List.range m).flatMap fun _ => insBits [(4, 0, 0)] := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [List.replicate_succ', insBits_append, ih, List.range_succ,
          List.flatMap_append]
        simp
  exact this n

end

end RegisterAutomata.PSpace.Hard.Numbering
