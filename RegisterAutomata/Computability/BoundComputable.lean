import RegisterAutomata.Dense.DenseEquivalence
import Mathlib.Computability.Partrec

namespace RegisterAutomata.BoundComputable

theorem nat_pow_primrec : Primrec₂ (fun x y : Nat => x ^ y) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem factorial_primrec : Primrec Nat.factorial := by
  have hstep : Primrec₂ (fun n v : Nat => (n+1)*v) :=
    Primrec.nat_mul.comp₂ (Primrec.nat_add.comp₂ Primrec₂.left (Primrec₂.const 1))
      Primrec₂.right
  have h := Primrec.nat_rec₁ 1 hstep
  apply h.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.factorial_succ, ih]

theorem formBound_primrec : Primrec OrderedAtoms.formBound := by
  have htwice : Primrec (fun n : Nat => 2*n) :=
    Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  have hsize : Primrec (fun n : Nat => 2*n+1) :=
    Primrec.nat_add.comp htwice (Primrec.const 1)
  have hexp : Primrec (fun n : Nat => (2*n)*n) := Primrec.nat_mul.comp htwice Primrec.id
  exact Primrec.nat_mul.comp
    (Primrec.nat_mul.comp hsize (nat_pow_primrec.comp (Primrec.const 3) hexp))
    (factorial_primrec.comp hsize)

theorem configBound_primrec : Primrec₂ OrderedAtoms.configBound := by
  have hsize : Primrec (fun z : Nat × Nat => z.2+1) :=
    Primrec.nat_add.comp Primrec.snd (Primrec.const 1)
  exact Primrec.nat_mul.comp
    (Primrec.nat_mul.comp Primrec.fst (nat_pow_primrec.comp hsize Primrec.snd))
    (formBound_primrec.comp Primrec.snd)

abbrev PairSizes := (Nat × Nat) × (Nat × Nat)

def pairBound (s : PairSizes) : Nat :=
  Dense.equivalenceBound s.1.1 s.1.2 s.2.1 s.2.2

theorem pairBound_primrec : Primrec pairBound :=
  Primrec.nat_add.comp (configBound_primrec.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd))
    (configBound_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))

theorem pairBound_computable : Computable pairBound := pairBound_primrec.to_comp

end RegisterAutomata.BoundComputable
