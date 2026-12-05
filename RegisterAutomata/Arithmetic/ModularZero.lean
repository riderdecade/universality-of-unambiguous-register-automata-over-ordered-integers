import Mathlib.NumberTheory.Chebyshev

/-! Deterministic exact zero testing by small moduli. The modulus values have
O(log H) bits when 0 <= S < 2^H. -/
namespace RegisterAutomata.ModularZero

theorem linear_lt_power (H : Nat) : 4 * H + 5 < 2 ^ (3 * H + 4) := by
  induction H with
  | zero => norm_num
  | succ H ih =>
      have he : 2 ^ (3 * (H+1) + 4) = 8 * 2 ^ (3 * H + 4) := by
        rw [show 3 * (H+1) + 4 = (3*H+4)+3 by omega, pow_add]
        ring
      rw [he]
      omega

theorem lcm_large (H : Nat) : 2 ^ H < Nat.lcmUpto (4 * (H+1)) := by
  have hb := Chebyshev.two_pow_le_mul_lcmUpto (4*(H+1))
  have hp : (4*(H+1)+1) * 2^H < 2^(4*(H+1)) := by
    rw [show 4*(H+1) = H+(3*H+4) by omega, pow_add]
    have h := Nat.mul_lt_mul_of_pos_left (linear_lt_power H) (pow_pos (by decide : 0 < (2 : Nat)) H)
    nlinarith
  by_contra hn
  have hs : Nat.lcmUpto (4*(H+1)) ≤ 2^H := le_of_not_gt hn
  have hm := Nat.mul_le_mul_left (4*(H+1)+1) hs
  omega

theorem zero_iff_all_dvd (S H : Nat) (hS : S < 2^H) :
    S = 0 ↔ ∀ m : Nat, 1 ≤ m → m ≤ 4*(H+1) → m ∣ S := by
  constructor
  · intro h m _ _
    simp [h]
  · intro h
    have hd : Nat.lcmUpto (4*(H+1)) ∣ S := by
      simp only [Nat.lcmUpto, Finset.lcm_dvd_iff, Finset.mem_Icc]
      intro m hm
      exact h m hm.1 hm.2
    by_contra hn
    have hs := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
    have hl := lcm_large H
    omega

theorem zero_iff_all_mod (S H : Nat) (hS : S < 2^H) :
    S = 0 ↔ ∀ m : Nat, 1 ≤ m → m ≤ 4*(H+1) → S % m = 0 := by
  rw [zero_iff_all_dvd S H hS]
  simp only [Nat.dvd_iff_mod_eq_zero]

def check (S H : Nat) : Bool :=
  (List.range (4*(H+1)+1)).all (fun m => decide (m = 0 ∨ S % m = 0))

theorem check_iff (S H : Nat) (hS : S < 2^H) : check S H = true ↔ S = 0 := by
  simp only [check, List.all_eq_true, decide_eq_true_eq, List.mem_range]
  constructor
  · intro h
    apply (zero_iff_all_mod S H hS).mpr
    intro m hm hmax
    exact (h m (by omega)).resolve_left (by omega)
  · intro hs m _
    simp [hs]

theorem integer_zero_iff_all_mod (S : Int) (H : Nat) (h0 : 0 ≤ S) (hS : S < (2 : Int)^H) :
    S = 0 ↔ ∀ m : Nat, 1 ≤ m → m ≤ 4*(H+1) → S % (m : Int) = 0 := by
  have hc : (S.toNat : Int) = S := Int.toNat_of_nonneg h0
  have hn : S.toNat < 2^H := by exact_mod_cast (show (S.toNat : Int) < (2 : Int)^H by simpa only [hc] using hS)
  constructor
  · intro hs m _ _
    simp [hs]
  · intro h
    have hz : S.toNat = 0 := (zero_iff_all_dvd S.toNat H hn).mpr (by
      intro m hm hb
      have hd : (m : Int) ∣ S := Int.dvd_of_emod_eq_zero (h m hm hb)
      rw [← hc] at hd
      exact_mod_cast hd)
    simpa only [hz, Int.natCast_zero] using hc.symm

end RegisterAutomata.ModularZero
