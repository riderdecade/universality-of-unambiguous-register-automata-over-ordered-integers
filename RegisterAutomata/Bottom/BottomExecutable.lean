import RegisterAutomata.Bottom.BottomTrace
import RegisterAutomata.Model.ControlRename
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

namespace RegisterAutomata.BottomInteger

def boolDigit : Bool ≃ Fin 2 where
  toFun b := ⟨b.toNat, by cases b <;> decide⟩
  invFun n := n.val == 1
  left_inv b := by cases b <;> rfl
  right_inv n := by fin_cases n <;> rfl

def maskDigits (k : Nat) : Mask k ≃ (Fin k → Fin 2) where
  toFun m i := boolDigit (m i)
  invFun d i := boolDigit.symm (d i)
  left_inv m := by funext i; exact boolDigit.symm_apply_apply (m i)
  right_inv d := by funext i; exact boolDigit.apply_symm_apply (d i)

/-- Executable control numbering. A bottom mask is represented by k binary digits. -/
def executableCodec (q k : Nat) : (Fin q × Mask k) ≃ Fin (q*2^k) :=
  (Equiv.prodCongr (Equiv.refl _) ((maskDigits k).trans finFunctionFinEquiv)).trans finProdFinEquiv

def executableCompile {a q k c : Nat} (A : Automaton a q k c) (zero : Fin c) :
    Automaton a (q*2^k) k c where
  initial := executableCodec q k (A.initial, fun _ => true)
  final s := A.final ((executableCodec q k).symm s).1
  guard s letter t :=
    let os := (executableCodec q k).symm s
    let ns := (executableCodec q k).symm t
    .conj (canonicalGuard false os.2 zero)
      (.conj (canonicalGuard true ns.2 zero) (translateGuard os.2 ns.2 (A.guard os.1 letter ns.1)))

/-- Only the proof-side renaming mentions the previous noncomputable numbering. -/
noncomputable def executableRename {a q k c : Nat} (A : Automaton a q k c) (zero : Fin c) :
    ControlRename (executableCompile A zero) (compile A zero) where
  control := (executableCodec q k).symm.trans (controlEquiv q k)
  letter := Equiv.refl _
  initial := by simp [executableCompile,compile]
  final s := by simp [executableCompile,compile]
  guard s letter t := by simp [executableCompile,compile]

theorem executable_input {a q k c : Nat} (A : Automaton a q k c) (zero : Fin c)
    (D : Type) (x : Letter D a) : (executableRename A zero).input D x = x := rfl

theorem executable_dimension (q k : Nat) : controlCount q k = q*2^k := by
  simp [controlCount,Mask]

theorem executable_codec_roundtrip (q k : Nat) (s : Fin q × Mask k) :
    (executableCodec q k).symm (executableCodec q k s) = s :=
  (executableCodec q k).symm_apply_apply s

end RegisterAutomata.BottomInteger
