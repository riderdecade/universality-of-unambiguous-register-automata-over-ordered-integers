import RegisterAutomata.Bottom.BottomGuard
import RegisterAutomata.Model.IntegerInput
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

namespace RegisterAutomata.BottomInteger
attribute [local instance] valueLT

abbrev controlCount (q k : Nat) := Fintype.card (Fin q × Mask k)
noncomputable def controlEquiv (q k : Nat) :
    (Fin q × Mask k) ≃ Fin (controlCount q k) := Fintype.equivFin _

def conjunction {k c : Nat} : List (Guard k c) → Guard k c
  | [] => .truth
  | g :: gs => .conj g (conjunction gs)

theorem conjunction_eval {k c : Nat} (cs : Fin c → Int) (input : Int)
    (old new : Fin k → Int) (gs : List (Guard k c)) :
    (conjunction gs).eval cs input old new ↔ ∀ g ∈ gs, g.eval cs input old new := by
  induction gs with
  | nil => simp [conjunction, Guard.eval]
  | cons g gs ih => simp [conjunction, Guard.eval, ih]

def canonicalGuard {k c : Nat} (isNew : Bool) (m : Mask k) (zero : Fin c) : Guard k c :=
  conjunction (List.ofFn fun i : Fin k =>
    if m i then .equal (if isNew then .new i else .old i) (.constant zero) else .truth)

theorem canonicalGuard_eval {k c : Nat} (cs : Fin c → Int) (zero : Fin c)
    (hz : cs zero = 0) (input : Int) (old new : Fin k → Int) (m : Mask k) (b : Bool) :
    (canonicalGuard b m zero).eval cs input old new ↔ Canonical m (if b then new else old) := by
  rw [canonicalGuard, conjunction_eval]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Canonical]
  all_goals
    apply forall_congr'
    intro i
    cases m i <;> simp [Guard.eval, Term.eval, hz]

noncomputable def encodeConfiguration {q k : Nat} (s : Configuration Value q k) :
    Configuration Int (controlCount q k) k :=
  (controlEquiv q k (s.1, encodeMask s.2), encodePayload s.2)

noncomputable def decodeConfiguration {q k : Nat} (s : Configuration Int (controlCount q k) k) :
    Configuration Value q k :=
  ((controlEquiv q k).symm s.1 |>.1,
    decode ((controlEquiv q k).symm s.1).2 s.2)

def CanonicalConfiguration {q k : Nat} (s : Configuration Int (controlCount q k) k) : Prop :=
  Canonical ((controlEquiv q k).symm s.1).2 s.2

theorem decodeConfiguration_encode {q k : Nat} (s : Configuration Value q k) :
    decodeConfiguration (encodeConfiguration s) = s := by
  simp [decodeConfiguration, encodeConfiguration, decode_encode]

theorem encodeConfiguration_canonical {q k : Nat} (s : Configuration Value q k) :
    CanonicalConfiguration (encodeConfiguration s) := by
  simpa [CanonicalConfiguration, encodeConfiguration] using encode_canonical s.2

theorem encodeConfiguration_decode {q k : Nat} (s : Configuration Int (controlCount q k) k)
    (h : CanonicalConfiguration s) : encodeConfiguration (decodeConfiguration s) = s := by
  apply Prod.ext
  · simp [encodeConfiguration, decodeConfiguration, encodeMask_decode]
  · exact encodePayload_decode _ _ h

theorem encodeConfiguration_injective {q k : Nat} :
    Function.Injective (@encodeConfiguration q k) := by
  intro s t h
  simpa only [decodeConfiguration_encode] using congrArg decodeConfiguration h

noncomputable def compile {a q k c : Nat} (A : Automaton a q k c) (zero : Fin c) :
    Automaton a (controlCount q k) k c where
  initial := controlEquiv q k (A.initial, fun _ => true)
  final s := A.final ((controlEquiv q k).symm s).1
  guard s letter t :=
    let os := (controlEquiv q k).symm s
    let ns := (controlEquiv q k).symm t
    .conj (canonicalGuard false os.2 zero)
      (.conj (canonicalGuard true ns.2 zero) (translateGuard os.2 ns.2 (A.guard os.1 letter ns.1)))

theorem step_decode_iff {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → Int) (zero : Fin c) (hz : cs zero = 0)
    (s t : Configuration Int (controlCount q k) k) (x : Letter Int a) :
    Step (compile A zero) cs s x t ↔
      CanonicalConfiguration s ∧ CanonicalConfiguration t ∧
      Step A (fun j => some (cs j)) (decodeConfiguration s) (mapLetter some x)
        (decodeConfiguration t) := by
  unfold Step compile
  simp only [Guard.eval, canonicalGuard_eval cs zero hz, Bool.false_eq_true, ↓reduceIte]
  rw [← guard_eval_decode_iff]
  rfl

theorem step_encode_iff {a q k c : Nat} (A : Automaton a q k c)
    (cs : Fin c → Int) (zero : Fin c) (hz : cs zero = 0)
    (s t : Configuration Value q k) (x : Letter Int a) :
    Step (compile A zero) cs (encodeConfiguration s) x (encodeConfiguration t) ↔
      Step A (fun j => some (cs j)) s (mapLetter some x) t := by
  rw [step_decode_iff A cs zero hz]
  simp only [encodeConfiguration_canonical, decodeConfiguration_encode, true_and]

theorem compile_initial {a q k c : Nat} (A : Automaton a q k c) (zero : Fin c) :
    encodeConfiguration (A.initial, fun _ => (none : Value)) =
      ((compile A zero).initial, fun _ => (0 : Int)) := rfl

theorem compile_final {a q k c : Nat} (A : Automaton a q k c) (zero : Fin c)
    (s : Configuration Value q k) :
    (compile A zero).final (encodeConfiguration s).1 = A.final s.1 := by
  simp [compile, encodeConfiguration]

end RegisterAutomata.BottomInteger
