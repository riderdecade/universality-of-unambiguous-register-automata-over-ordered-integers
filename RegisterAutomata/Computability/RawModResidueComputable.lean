import RegisterAutomata.Computability.RawModPowerComputable
import RegisterAutomata.Arithmetic.RawModResidue

namespace RegisterAutomata.RawMod

/-- This wrapper is used only to transfer the PR certificate through valid finite sums. -/
def boundedResidue (M : Nat → Nat → Nat) (u v : Nat → Nat) (m n L : Nat) : Nat :=
  sum (fun e => sum (fun j =>
    sum (fun i => (u i % m)*boundedEntry M m n e i j) m n * (v j % m)) m n) m (L+1)

theorem boundedResidue_eq (M : Nat → Nat → Nat) (u v : Nat → Nat) (m n L : Nat) :
    boundedResidue M u v m n L = residue M u v m n L := by
  apply sum_congr
  intro e _
  apply sum_congr
  intro j hj
  congr 1
  apply sum_congr
  intro i hi
  rw [boundedEntry_eq M m n e i j hi hj]

variable {α : Type} [Primcodable α]

theorem sum_family_primrec (f : α → Nat → Nat) (hf : Primrec₂ f)
    (m n : α → Nat) (hm : Primrec m) (hn : Primrec n) :
    Primrec (fun p => sum (f p) (m p) (n p)) :=
  (sum_primrec f hf).comp (Primrec.id.pair (hm.pair hn))

section Certificate
attribute [local irreducible] boundedEntry

theorem boundedResidue_primrec (M : α → Nat → Nat → Nat) (u v : α → Nat → Nat)
    (m n L : α → Nat)
    (hM : Primrec (fun p : α × Nat × Nat => M p.1 p.2.1 p.2.2))
    (hu : Primrec₂ u) (hv : Primrec₂ v) (hm : Primrec m) (hn : Primrec n) (hL : Primrec L) :
    Primrec (fun p => boundedResidue (M p) (u p) (v p) (m p) (n p) (L p)) := by
  let P := α × Nat × Nat
  have ha : Primrec (fun p : P × Nat => p.1.1) := Primrec.fst.comp Primrec.fst
  have he : Primrec (fun p : P × Nat => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hj : Primrec (fun p : P × Nat => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hi : Primrec (fun p : P × Nat => p.2) := Primrec.snd
  have hp : Primrec (fun p : P × Nat =>
      (p.1.1,m p.1.1,n p.1.1,p.1.2.1,p.2,p.1.2.2) : P × Nat → EntryArgs α) :=
    ha.pair ((hm.comp ha).pair ((hn.comp ha).pair (he.pair (hi.pair hj))))
  have hf : Primrec₂ (fun p : P => fun i =>
      (u p.1 i % m p.1)*boundedEntry (M p.1) (m p.1) (n p.1) p.2.1 i p.2.2) :=
    Primrec.nat_mul.comp (Primrec.nat_mod.comp (hu.comp ha hi) (hm.comp ha))
      ((boundedEntry_primrec M hM).comp hp)
  have hs : Primrec (fun p : P =>
      sum (fun i => (u p.1 i % m p.1)*boundedEntry (M p.1) (m p.1) (n p.1) p.2.1 i p.2.2)
        (m p.1) (n p.1)) :=
    sum_family_primrec _ hf _ _ (hm.comp Primrec.fst) (hn.comp Primrec.fst)
  have hpack : Primrec (fun p : (α × Nat) × Nat => (p.1.1,p.1.2,p.2)) :=
    (Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  have hg : Primrec₂ (fun p : α × Nat => fun j =>
      sum (fun i => (u p.1 i % m p.1)*boundedEntry (M p.1) (m p.1) (n p.1) p.2 i j)
        (m p.1) (n p.1) * (v p.1 j % m p.1)) :=
    Primrec.nat_mul.comp (hs.comp hpack)
      (Primrec.nat_mod.comp (hv.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (hm.comp (Primrec.fst.comp Primrec.fst)))
  have ht : Primrec₂ (fun p : α => fun e =>
      sum (fun j => sum (fun i => (u p i % m p)*boundedEntry (M p) (m p) (n p) e i j)
        (m p) (n p) * (v p j % m p)) (m p) (n p)) :=
    sum_family_primrec _ hg _ _ (hm.comp Primrec.fst) (hn.comp Primrec.fst)
  exact sum_family_primrec _ ht _ _ hm (Primrec.nat_add.comp hL (Primrec.const 1))
end Certificate

theorem residue_primrec (M : α → Nat → Nat → Nat) (u v : α → Nat → Nat)
    (m n L : α → Nat)
    (hM : Primrec (fun p : α × Nat × Nat => M p.1 p.2.1 p.2.2))
    (hu : Primrec₂ u) (hv : Primrec₂ v) (hm : Primrec m) (hn : Primrec n) (hL : Primrec L) :
    Primrec (fun p => residue (M p) (u p) (v p) (m p) (n p) (L p)) :=
  (boundedResidue_primrec M u v m n L hM hu hv hm hn hL).of_eq
    (fun _ => boundedResidue_eq _ _ _ _ _ _)

theorem residue_computable (M : α → Nat → Nat → Nat) (u v : α → Nat → Nat)
    (m n L : α → Nat)
    (hM : Primrec (fun p : α × Nat × Nat => M p.1 p.2.1 p.2.2))
    (hu : Primrec₂ u) (hv : Primrec₂ v) (hm : Primrec m) (hn : Primrec n) (hL : Primrec L) :
    Computable (fun p => residue (M p) (u p) (v p) (m p) (n p) (L p)) :=
  (residue_primrec M u v m n L hM hu hv hm hn hL).to_comp

end RegisterAutomata.RawMod
