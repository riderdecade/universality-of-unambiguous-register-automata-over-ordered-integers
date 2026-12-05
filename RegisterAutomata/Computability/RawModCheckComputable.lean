import RegisterAutomata.Computability.RawModResidueComputable
import RegisterAutomata.Arithmetic.RawModCheck

namespace RegisterAutomata.RawMod
variable {α : Type} [Primcodable α]

section Certificate
attribute [local irreducible] residue

theorem checkThrough_primrec (M u v : α → Nat → Nat → Nat) (n L : α → Nat)
    (hM : Primrec (fun p : α × Nat × Nat => M p.1 p.2.1 p.2.2))
    (hu : Primrec (fun p : α × Nat × Nat => u p.1 p.2.1 p.2.2))
    (hv : Primrec (fun p : α × Nat × Nat => v p.1 p.2.1 p.2.2))
    (hn : Primrec n) (hL : Primrec L) :
    Primrec₂ (fun p => checkThrough (M p) (u p) (v p) (n p) (L p)) := by
  have hM' : Primrec (fun p : (α × Nat) × Nat × Nat => M p.1.1 p.2.1 p.2.2) :=
    hM.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have ha : Primrec (fun p : (α × Nat) × Nat => p.1.1) := Primrec.fst.comp Primrec.fst
  have hm : Primrec (fun p : α × Nat => p.2+1) := Primrec.nat_add.comp Primrec.snd (Primrec.const 1)
  have hu' : Primrec₂ (fun p : α × Nat => u p.1 (p.2+1)) :=
    hu.comp (ha.pair ((hm.comp Primrec.fst).pair Primrec.snd))
  have hv' : Primrec₂ (fun p : α × Nat => v p.1 (p.2+1)) :=
    hv.comp (ha.pair ((hm.comp Primrec.fst).pair Primrec.snd))
  have hr : Primrec₂ (fun p : α => fun b =>
      residue (M p) (u p (b+1)) (v p (b+1)) (b+1) (n p) (L p)) :=
    residue_primrec (fun p : α × Nat => M p.1)
      (fun p : α × Nat => u p.1 (p.2+1)) (fun p : α × Nat => v p.1 (p.2+1))
      (fun p => p.2+1) (fun p => n p.1) (fun p => L p.1)
      hM' hu' hv' hm (hn.comp Primrec.fst) (hL.comp Primrec.fst)
  have hs : Primrec₂ (fun p : α => fun z : Nat × Bool =>
      if residue (M p) (u p (z.1+1)) (v p (z.1+1)) (z.1+1) (n p) (L p)=0
      then z.2 else false) :=
    Primrec.ite (Primrec.eq.comp (hr.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.const 0))
      (Primrec.snd.comp Primrec.snd) (Primrec.const false)
  apply (Primrec.nat_rec (Primrec.const true) hs).of_eq
  intro p b
  induction b with
  | zero => rfl
  | succ b ih =>
      change (if residue (M p) (u p (b+1)) (v p (b+1)) (b+1) (n p) (L p)=0
        then _ else false) = _
      rw [ih]
      by_cases hz : residue (M p) (u p (b+1)) (v p (b+1)) (b+1) (n p) (L p)=0
      · simp only [hz,ite_true,checkThrough,decide_true,Bool.true_and]
      · simp only [hz,ite_false,checkThrough,decide_false,Bool.false_and]
end Certificate

theorem checkZero_primrec (M u v : α → Nat → Nat → Nat) (n L H : α → Nat)
    (hM : Primrec (fun p : α × Nat × Nat => M p.1 p.2.1 p.2.2))
    (hu : Primrec (fun p : α × Nat × Nat => u p.1 p.2.1 p.2.2))
    (hv : Primrec (fun p : α × Nat × Nat => v p.1 p.2.1 p.2.2))
    (hn : Primrec n) (hL : Primrec L) (hH : Primrec H) :
    Primrec (fun p => checkZero (M p) (u p) (v p) (n p) (L p) (H p)) :=
  (checkThrough_primrec M u v n L hM hu hv hn hL).comp Primrec.id
    (Primrec.nat_mul.comp (Primrec.const 4) (Primrec.nat_add.comp hH (Primrec.const 1)))

theorem checkThrough_computable (M u v : α → Nat → Nat → Nat) (n L : α → Nat)
    (hM : Primrec (fun p : α × Nat × Nat => M p.1 p.2.1 p.2.2))
    (hu : Primrec (fun p : α × Nat × Nat => u p.1 p.2.1 p.2.2))
    (hv : Primrec (fun p : α × Nat × Nat => v p.1 p.2.1 p.2.2))
    (hn : Primrec n) (hL : Primrec L) :
    Computable₂ (fun p => checkThrough (M p) (u p) (v p) (n p) (L p)) :=
  (checkThrough_primrec M u v n L hM hu hv hn hL).to_comp

theorem checkZero_computable (M u v : α → Nat → Nat → Nat) (n L H : α → Nat)
    (hM : Primrec (fun p : α × Nat × Nat => M p.1 p.2.1 p.2.2))
    (hu : Primrec (fun p : α × Nat × Nat => u p.1 p.2.1 p.2.2))
    (hv : Primrec (fun p : α × Nat × Nat => v p.1 p.2.1 p.2.2))
    (hn : Primrec n) (hL : Primrec L) (hH : Primrec H) :
    Computable (fun p => checkZero (M p) (u p) (v p) (n p) (L p) (H p)) :=
  (checkZero_primrec M u v n L H hM hu hv hn hL hH).to_comp

end RegisterAutomata.RawMod
