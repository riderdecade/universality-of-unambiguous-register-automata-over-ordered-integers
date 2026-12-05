import RegisterAutomata.Computability.PostfixComputable
import RegisterAutomata.Dense.DenseWordCheck

namespace RegisterAutomata.PostfixGuard

/-- Zero denotes bottom; a positive rank denotes that positive rational atom. -/
def rankValue (n : Nat) : Dense.Value := if n = 0 then none else some (n : Rat)

theorem rankValue_injective : Function.Injective rankValue := by
  intro x y h
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · exact hy.symm
    · simp [rankValue, hy] at h
  · by_cases hy : y = 0
    · subst y
      simp [rankValue, hx] at h
    · simp only [rankValue, hx, hy, if_false, Option.some.injEq] at h
      exact_mod_cast h

theorem rankValue_lt_iff (x y : Nat) :
    @LT.lt Dense.Value Dense.valueLT (rankValue x) (rankValue y) ↔
      @LT.lt Nat valueLT x y := by
  change (match rankValue x, rankValue y with
    | some a, some b => a < b
    | _, _ => False) ↔ x ≠ 0 ∧ y ≠ 0 ∧ x + 1 ≤ y
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · subst x; subst y; simp [rankValue]
  · subst x; simp [rankValue, hy]
  · subst y; simp [rankValue, hx]
  · simp only [rankValue, hx, hy, if_false]
    have hc : ((x : Rat) < (y : Rat)) ↔ x < y := Nat.cast_lt
    rw [hc]
    omega

/-- Agreement with the exact dense-model relation, including incomparable bottom. -/
theorem check_rankValue {k c : Nat} (constants : Fin c → Nat) (input : Nat)
    (old new : Fin k → Nat) (g : Guard k c) :
    check constants input old new g =
      @Guard.check Dense.Value Dense.valueLT inferInstance Dense.valueDecidableLT k c
        (rankValue ∘ constants) (rankValue input) (rankValue ∘ old) (rankValue ∘ new) g := by
  apply Bool.eq_iff_iff.mpr
  exact (@Guard.check_eq_true_iff Nat valueLT inferInstance valueDecidableLT k c
    constants input old new g).trans
      ((@Guard.eval_map_iff Nat Dense.Value valueLT Dense.valueLT k c
        rankValue rankValue_injective rankValue_lt_iff constants input old new g).symm.trans
        (@Guard.check_eq_true_iff Dense.Value Dense.valueLT inferInstance
          Dense.valueDecidableLT k c (rankValue ∘ constants) (rankValue input)
          (rankValue ∘ old) (rankValue ∘ new) g).symm)

theorem execute_dense {k c : Nat} (constants : Fin c → Nat) (input : Nat)
    (old new : Fin k → Nat) (g : Guard k c) :
    execute (layout constants input old new, compile slots g) =
      @Guard.check Dense.Value Dense.valueLT inferInstance Dense.valueDecidableLT k c
        (rankValue ∘ constants) (rankValue input) (rankValue ∘ old) (rankValue ∘ new) g := by
  rw [execute_compile, check_rankValue]

end RegisterAutomata.PostfixGuard
