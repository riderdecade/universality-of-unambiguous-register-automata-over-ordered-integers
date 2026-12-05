import RegisterAutomata.Wire.WireDomainCode

namespace RegisterAutomata.WireAutomaton

abbrev PrefixRhsArgs := Nat × Nat × Nat

def prefixRhsSlot (p : PrefixRhsArgs) (r : Nat) : Nat :=
  if p.2.2 = 0 then 0
  else if r < p.1 then
    if r = p.2.2 then 0 else 1+r
  else if p.2.2+1 = p.1 then
    if p.2.1 = p.2.2 then 0 else 1+p.2.1
  else 1+r

abbrev PrefixCodeArgs := (Nat × Nat) × Nat × Nat

def prefixCode (p : PrefixCodeArgs) : Program :=
  andCode (if p.2.2 = 0 then truthCode else ltCode (1+(p.2.2-1)) 0)
    (allCodes ((List.range (p.1.1+p.1.2)).map fun r =>
      eqCode (1+(p.1.1+p.1.2)+r) (prefixRhsSlot (p.1.1,p.2.1,p.2.2) r)))

theorem prefixRhsSlot_primrec : Primrec₂ prefixRhsSlot := by
  have hs : Primrec (fun p : PrefixRhsArgs × Nat => p.1.1) := Primrec.fst.comp Primrec.fst
  have hz : Primrec (fun p : PrefixRhsArgs × Nat => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hj : Primrec (fun p : PrefixRhsArgs × Nat => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hr : Primrec (fun p : PrefixRhsArgs × Nat => p.2) := Primrec.snd
  have hold := Primrec.nat_add.comp (Primrec.const 1) hr
  exact Primrec.ite (Primrec.eq.comp hj (Primrec.const 0)) (Primrec.const 0)
    (Primrec.ite (Primrec.nat_lt.comp hr hs)
      (Primrec.ite (Primrec.eq.comp hr hj) (Primrec.const 0) hold)
      (Primrec.ite (Primrec.eq.comp (Primrec.nat_add.comp hj (Primrec.const 1)) hs)
        (Primrec.ite (Primrec.eq.comp hz hj) (Primrec.const 0)
          (Primrec.nat_add.comp (Primrec.const 1) hz)) hold))

theorem prefixCode_primrec : Primrec prefixCode := by
  have hs : Primrec (fun p : PrefixCodeArgs => p.1.1) := Primrec.fst.comp Primrec.fst
  have hk : Primrec (fun p : PrefixCodeArgs => p.1.2) := Primrec.snd.comp Primrec.fst
  have hz : Primrec (fun p : PrefixCodeArgs => p.2.1) := Primrec.fst.comp Primrec.snd
  have hj : Primrec (fun p : PrefixCodeArgs => p.2.2) := Primrec.snd.comp Primrec.snd
  have hn := Primrec.nat_add.comp hs hk
  have hhead := Primrec.ite (Primrec.eq.comp hj (Primrec.const 0)) (Primrec.const truthCode)
    (ltCode_primrec.comp
      (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_sub.comp hj (Primrec.const 1)))
      (Primrec.const 0))
  have he : Primrec₂ (fun (p : PrefixCodeArgs) (r : Nat) =>
      eqCode (1+(p.1.1+p.1.2)+r) (prefixRhsSlot (p.1.1,p.2.1,p.2.2) r)) :=
    eqCode_primrec.comp
      (Primrec.nat_add.comp
        ((Primrec.nat_add.comp (Primrec.const 1) hn).comp Primrec.fst) Primrec.snd)
      (prefixRhsSlot_primrec.comp
        ((hs.pair (hz.pair hj)).comp Primrec.fst) Primrec.snd)
  exact andCode_primrec.comp hhead
    (allCodes_primrec.comp (Primrec.list_map (Primrec.list_range.comp hn) he))

theorem prefixRhsSlot_spec {s k c : Nat} (spec : Prefix.CoreSpec s c)
    (j : Fin s) (r : Fin (s+k)) :
    prefixRhsSlot (s,spec.zeroAnchor.val,j.val) r.val =
      PostfixGuard.slots (Prefix.prefixRhs spec j r) := by
  unfold prefixRhsSlot Prefix.prefixRhs
  split_ifs <;> rfl

theorem prefixCode_spec {s k c : Nat} (spec : Prefix.CoreSpec s c) (j : Fin s) :
    prefixCode ((s,k),spec.zeroAnchor.val,j.val) =
      PostfixGuard.compile PostfixGuard.slots (Prefix.prefixGuard (k := k) spec j) := by
  unfold prefixCode Prefix.prefixGuard
  rw [range_map_ofFn]
  have he : (fun r : Fin (s+k) => eqCode (1+(s+k)+r.val)
      (prefixRhsSlot (s,spec.zeroAnchor.val,j.val) r.val)) =
      (fun r : Fin (s+k) => PostfixGuard.compile PostfixGuard.slots
        (Guard.equal (Term.new r) (Prefix.prefixRhs spec j r))) := by
    funext r
    rw [prefixRhsSlot_spec]
    rfl
  rw [he,code_all]
  split_ifs <;> rfl

end RegisterAutomata.WireAutomaton
