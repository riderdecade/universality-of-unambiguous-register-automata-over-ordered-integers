import RegisterAutomata.Computability.RawModPowerTable

namespace RegisterAutomata.RawMod

theorem lookup_primrec : Primrec (fun p : PowerTable × Nat × Nat × Nat => lookup p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hr : Primrec (fun p : PowerTable × Nat × Nat × Nat => p.1[p.2.1]?.getD []) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.const [])
  have hc := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp hr (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))) (Primrec.const [])
  exact (Primrec.option_getD.comp
    (Primrec.list_getElem?.comp hc (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) (Primrec.const 0)).of_eq
      (fun p => by simp only [lookup,List.getD_eq_getElem?_getD])

variable {α : Type} [Primcodable α]

theorem tabulate_primrec (f : α → Nat → Nat → Nat → Nat)
    (hf : Primrec (fun p : α × Nat × Nat × Nat => f p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    Primrec (fun p : α × Nat × Nat => tabulate p.2.1 p.2.2 (f p.1)) := by
  apply Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)))
  apply Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  apply Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
  exact hf.comp ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
    ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))

abbrev SquareParams := PowerTable × Nat × Nat × Nat × Nat × Nat

attribute [local irreducible] lookup

theorem tableSquare_primrec : Primrec (fun p : SquareParams => tableSquare p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  have ht : Primrec (fun p : SquareParams => p.1) := Primrec.fst
  have hm : Primrec (fun p : SquareParams => p.2.1) := Primrec.fst.comp Primrec.snd
  have hn : Primrec (fun p : SquareParams => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hd : Primrec (fun p : SquareParams => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hi : Primrec (fun p : SquareParams => p.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hj : Primrec (fun p : SquareParams => p.2.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hf : Primrec₂ (fun p : SquareParams => fun z => lookup p.1 p.2.2.2.1 p.2.2.2.2.1 z * lookup p.1 p.2.2.2.1 z p.2.2.2.2.2) :=
    Primrec.nat_mul.comp
      (lookup_primrec.comp ((ht.comp Primrec.fst).pair ((hd.comp Primrec.fst).pair ((hi.comp Primrec.fst).pair Primrec.snd))))
      (lookup_primrec.comp ((ht.comp Primrec.fst).pair ((hd.comp Primrec.fst).pair (Primrec.snd.pair (hj.comp Primrec.fst)))))
  exact (sum_primrec _ hf).comp (Primrec.id.pair (hm.pair hn))

abbrev StepParams (α : Type) := α × PowerTable × Nat × Nat

attribute [local irreducible] tableSquare

theorem tableStep_primrec (M : α → Nat → Nat → Nat)
    (hM : Primrec (fun p : α × Nat × Nat => M p.1 p.2.1 p.2.2)) :
    Primrec (fun p : StepParams α × Nat × Nat × Nat =>
      tableStep (M p.1.1) p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2.1 p.2.2.2) := by
  let P := StepParams α × Nat × Nat × Nat
  have ha : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have ht : Primrec (fun p : P => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hm : Primrec (fun p : P => p.1.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hn : Primrec (fun p : P => p.1.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have he : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have hi : Primrec (fun p : P => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hj : Primrec (fun p : P => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hd := Primrec.nat_div.comp he (Primrec.const 2)
  have hs := tableSquare_primrec.comp (ht.pair (hm.pair (hn.pair (hd.pair (hi.pair hj)))))
  have hf : Primrec₂ (fun p : P => fun z =>
      tableSquare p.1.2.1 p.1.2.2.1 p.1.2.2.2 (p.2.1/2) p.2.2.1 z * (M p.1.1 z p.2.2.2 % p.1.2.2.1)) :=
    Primrec.nat_mul.comp
      (tableSquare_primrec.comp ((ht.comp Primrec.fst).pair ((hm.comp Primrec.fst).pair
        ((hn.comp Primrec.fst).pair ((hd.comp Primrec.fst).pair ((hi.comp Primrec.fst).pair Primrec.snd))))))
      (Primrec.nat_mod.comp (hM.comp ((ha.comp Primrec.fst).pair (Primrec.snd.pair (hj.comp Primrec.fst)))) (hm.comp Primrec.fst))
  have ho := (sum_primrec _ hf).comp (Primrec.id.pair (hm.pair hn))
  exact Primrec.ite (Primrec.eq.comp he (Primrec.const 0))
    (Primrec.nat_mod.comp (Primrec.ite (Primrec.eq.comp hi hj) (Primrec.const 1) (Primrec.const 0)) hm)
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp he (Primrec.const 2)) (Primrec.const 0)) hs ho)

abbrev PowerParams (α : Type) := α × Nat × Nat × Nat

attribute [local irreducible] tableStep

theorem tablePower_primrec (M : α → Nat → Nat → Nat)
    (hM : Primrec (fun p : α × Nat × Nat => M p.1 p.2.1 p.2.2)) :
    Primrec₂ (fun p : PowerParams α => fun fuel => tablePower (M p.1) p.2.1 p.2.2.1 p.2.2.2 fuel) := by
  have hm : Primrec (fun p : PowerParams α => p.2.1) := Primrec.fst.comp Primrec.snd
  have hn : Primrec (fun p : PowerParams α => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hE : Primrec (fun p : PowerParams α => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hf : Primrec (fun p : PowerParams α × Nat × Nat × Nat =>
      (if p.2.2.1=p.2.2.2 then 1 else 0)%p.1.2.1) :=
    Primrec.nat_mod.comp
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) (Primrec.const 1) (Primrec.const 0))
      (hm.comp Primrec.fst)
  have hb : Primrec (fun p : PowerParams α =>
      tabulate p.2.2.2 p.2.2.1 (fun _ i j => (if i=j then 1 else 0)%p.2.1)) :=
    (tabulate_primrec (fun p : PowerParams α => fun (_ : Nat) i j => (if i=j then 1 else 0)%p.2.1) hf).comp
      (Primrec.id.pair (hE.pair hn))
  have hs : Primrec₂ (fun p : PowerParams α => fun z : Nat × PowerTable =>
      tabulate p.2.2.2 p.2.2.1 (tableStep (M p.1) z.2 p.2.1 p.2.2.1)) :=
    (tabulate_primrec (fun p : StepParams α => tableStep (M p.1) p.2.1 p.2.2.1 p.2.2.2)
      (tableStep_primrec M hM)).comp
      (((Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.snd).pair
        ((hm.comp Primrec.fst).pair (hn.comp Primrec.fst)))).pair
        ((hE.comp Primrec.fst).pair (hn.comp Primrec.fst)))
  apply (Primrec.nat_rec hb hs).of_eq
  intro p fuel
  induction fuel with
  | zero => rfl
  | succ fuel ih => exact congrArg (fun t => tabulate p.2.2.2 p.2.2.1 (tableStep (M p.1) t p.2.1 p.2.2.1)) ih

abbrev PowerArgs (α : Type) := α × Nat × Nat × Nat × Nat × Nat × Nat

attribute [local irreducible] tablePower

theorem boundedPower_primrec (M : α → Nat → Nat → Nat)
    (hM : Primrec (fun p : α × Nat × Nat => M p.1 p.2.1 p.2.2)) :
    Primrec (fun p : PowerArgs α => boundedPower (M p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2) := by
  have hm : Primrec (fun p : PowerArgs α => p.2.1) := Primrec.fst.comp Primrec.snd
  have hn : Primrec (fun p : PowerArgs α => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hf : Primrec (fun p : PowerArgs α => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have he : Primrec (fun p : PowerArgs α => p.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hi : Primrec (fun p : PowerArgs α => p.2.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hj : Primrec (fun p : PowerArgs α => p.2.2.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have ht := (tablePower_primrec M hM).comp (Primrec.fst.pair (hm.pair (hn.pair he))) hf
  have hl := lookup_primrec.comp (ht.pair (he.pair (hi.pair hj)))
  apply (Primrec.ite ((Primrec.nat_lt.comp hi hn).and (Primrec.nat_lt.comp hj hn)) hl (Primrec.const 0)).of_eq
  intro p
  exact (boundedPower_table _ _ _ _ _ _ _).symm

theorem log2_primrec : Primrec Nat.log2 := by
  have hp : PrimrecRel (fun n k : Nat => (n=0 ∧ k=0) ∨ (2^k≤n ∧ n<2^(k+1))) :=
    ((Primrec.eq.comp Primrec.fst (Primrec.const 0)).and (Primrec.eq.comp Primrec.snd (Primrec.const 0))).or
      ((Primrec.nat_le.comp (BoundComputable.nat_pow_primrec.comp (Primrec.const 2) Primrec.snd) Primrec.fst).and
        (Primrec.nat_lt.comp Primrec.fst (BoundComputable.nat_pow_primrec.comp (Primrec.const 2)
          (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))))
  apply Primrec.of_graph ⟨id,Primrec.id,Nat.log2_le_self⟩
  apply hp.of_eq
  intro n k
  change (n=0 ∧ k=0) ∨ (2^k≤n ∧ n<2^(k+1)) ↔ Nat.log2 n=k
  by_cases h : n=0
  · simp [h,Nat.log2_zero,eq_comm]
  · simp [h,Nat.log2_eq_iff h]

abbrev EntryArgs (α : Type) := α × Nat × Nat × Nat × Nat × Nat

theorem boundedEntry_primrec (M : α → Nat → Nat → Nat)
    (hM : Primrec (fun p : α × Nat × Nat => M p.1 p.2.1 p.2.2)) :
    Primrec (fun p : EntryArgs α => boundedEntry (M p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  have hm : Primrec (fun p : EntryArgs α => p.2.1) := Primrec.fst.comp Primrec.snd
  have hn : Primrec (fun p : EntryArgs α => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have he : Primrec (fun p : EntryArgs α => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hi : Primrec (fun p : EntryArgs α => p.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hj : Primrec (fun p : EntryArgs α => p.2.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact (boundedPower_primrec M hM).comp (Primrec.fst.pair (hm.pair (hn.pair
    ((Primrec.nat_add.comp (log2_primrec.comp he) (Primrec.const 1)).pair (he.pair (hi.pair hj))))))

theorem boundedPower_computable (M : α → Nat → Nat → Nat)
    (hM : Primrec (fun p : α × Nat × Nat => M p.1 p.2.1 p.2.2)) :
    Computable (fun p : PowerArgs α => boundedPower (M p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2) :=
  (boundedPower_primrec M hM).to_comp

theorem boundedEntry_computable (M : α → Nat → Nat → Nat)
    (hM : Primrec (fun p : α × Nat × Nat => M p.1 p.2.1 p.2.2)) :
    Computable (fun p : EntryArgs α => boundedEntry (M p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) :=
  (boundedEntry_primrec M hM).to_comp

end RegisterAutomata.RawMod
