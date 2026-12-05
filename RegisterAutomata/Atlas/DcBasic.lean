import RegisterAutomata.Atlas.AtlasDefs
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Ring

/-! Reading binary numbers from the atlas bit codes. -/

namespace Dc

open AtlasA

def ofBits (l : List Bool) : ℕ := l.foldl (fun acc b => 2 * acc + bif b then 1 else 0) 0

def lead (s : List Bool) : ℕ := s.findIdx (fun b => !b)

/-- Read `codeNat m` from the front; returns `m` and the remainder. -/
def readNat (s : List Bool) : ℕ × List Bool :=
  (ofBits ((s.drop (lead s + 1)).take (lead s)), s.drop (lead s + 1 + lead s))

theorem bit_val (m j : ℕ) : (bif m.testBit j then 1 else 0) = m / 2 ^ j % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ j) with h | h <;> simp [h]

theorem foldl_bits (m : ℕ) : ∀ (j acc : ℕ),
    ((List.range j).reverse.map m.testBit).foldl
      (fun acc b => 2 * acc + bif b then 1 else 0) acc = acc * 2 ^ j + m % 2 ^ j := by
  intro j
  induction j with
  | zero => intro acc; simp [Nat.mod_one]
  | succ j ih =>
    intro acc
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.map_cons, List.foldl_cons]
    rw [ih, bit_val, Nat.mod_pow_succ, Nat.pow_succ]
    ring

theorem ofBits_bin (m : ℕ) : ofBits (bin m) = m := by
  unfold ofBits bin
  rw [foldl_bits]
  simp only [Nat.zero_mul, Nat.zero_add]
  exact Nat.mod_eq_of_lt Nat.lt_log2_self

theorem lead_rep (u : List Bool) : ∀ L, lead (List.replicate L true ++ false :: u) = L := by
  intro L
  induction L with
  | zero => simp [lead, List.findIdx_cons]
  | succ L ih => simp only [lead] at ih ⊢; simp [List.replicate_succ, List.findIdx_cons, ih]

theorem lead_pack (y t : List Bool) : lead (pack y ++ t) = y.length := by
  unfold pack; rw [List.append_assoc, List.cons_append, lead_rep]

theorem readNat_pack (y t : List Bool) : readNat (pack y ++ t) = (ofBits y, t) := by
  unfold readNat
  rw [lead_pack]
  have e1 : List.drop (y.length + 1) (pack y ++ t) = y ++ t := by
    simp [pack, List.drop_append]
  have e2 : List.drop (y.length + 1 + y.length) (pack y ++ t) = t := by
    rw [← List.drop_drop, e1]; simp
  rw [e1, e2]; simp

theorem readNat_codeNat (m : ℕ) (t : List Bool) : readNat (codeNat m ++ t) = (m, t) := by
  unfold codeNat; rw [readNat_pack, ofBits_bin]

/-! Primitive recursiveness. -/

theorem ofBits_primrec : Primrec ofBits :=
  Primrec.list_foldl Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
      (Primrec.cond (Primrec.snd.comp Primrec.snd) (Primrec.const 1) (Primrec.const 0))).to₂

theorem lead_primrec : Primrec lead :=
  Primrec.list_findIdx Primrec.id (Primrec.not.comp Primrec.snd).to₂

theorem readNat_primrec : Primrec readNat :=
  Primrec.pair
    (ofBits_primrec.comp (Primrec.list_take.comp lead_primrec
      (Primrec.list_drop.comp (Primrec.succ.comp lead_primrec) Primrec.id)))
    (Primrec.list_drop.comp (Primrec.nat_add.comp (Primrec.succ.comp lead_primrec) lead_primrec)
      Primrec.id)

end Dc
