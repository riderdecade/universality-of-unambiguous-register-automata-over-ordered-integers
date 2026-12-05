import RegisterAutomata.Compact.CompactWireAtoms

namespace RegisterAutomata.CompactWire
open WireAutomaton

abbrev Environment := (Nat × Nat) × Nat × List Nat × List Nat × List Nat

def payloadSlot (k i : Nat) : Nat :=
  if i = 0 then 0 else if i ≤ k then i+1 else if i ≤ 2*k then i+2 else 1

def slotTag (p : Environment) (i : Nat) : Nat :=
  if i = 0 then p.2.1
  else if i ≤ p.1.1 then p.2.2.1[i-1]?.getD 0
  else if i ≤ 2*p.1.1 then p.2.2.2.1[i-(1+p.1.1)]?.getD 0
  else (p.2.2.2.2[i-(1+2*p.1.1)]?.getD 0)+1

def instructionCode (p : Environment) (op : PostfixGuard.Instruction) : Program :=
  let args := (p.1.2,slotTag p op.2.1,slotTag p op.2.2,
    payloadSlot p.1.1 op.2.1,payloadSlot p.1.1 op.2.2)
  if op.1 = 1 then equalityCode args else if op.1 = 2 then lessCode args else [op]

def translatedCode (p : Environment) (g : Program) : Program := g.flatMap (instructionCode p)

theorem payloadSlot_primrec : Primrec₂ payloadSlot := by
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 0)
    (Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))
      (Primrec.ite (Primrec.nat_le.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst))
        (Primrec.nat_add.comp Primrec.snd (Primrec.const 2)) (Primrec.const 1)))

theorem slotTag_primrec : Primrec₂ slotTag := by
  have hp : Primrec (fun p : Environment × Nat => p.1) := Primrec.fst
  have hk := Primrec.fst.comp (Primrec.fst.comp hp)
  have hi := Primrec.snd (α := Environment) (β := Nat)
  have ht := Primrec.fst.comp (Primrec.snd.comp hp)
  have ho := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hp))
  have hn := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hp)))
  have hc := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hp)))
  have htwo := Primrec.nat_mul.comp (Primrec.const 2) hk
  have old := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp ho (Primrec.nat_sub.comp hi (Primrec.const 1))) (Primrec.const 0)
  have new := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp hn (Primrec.nat_sub.comp hi (Primrec.nat_add.comp (Primrec.const 1) hk))) (Primrec.const 0)
  have con := Primrec.nat_add.comp
    (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp hc (Primrec.nat_sub.comp hi (Primrec.nat_add.comp (Primrec.const 1) htwo)))
      (Primrec.const 0)) (Primrec.const 1)
  exact Primrec.ite (Primrec.eq.comp hi (Primrec.const 0)) ht
    (Primrec.ite (Primrec.nat_le.comp hi hk) old (Primrec.ite (Primrec.nat_le.comp hi htwo) new con))

theorem instructionCode_primrec : Primrec₂ instructionCode := by
  have hp : Primrec (fun p : Environment × PostfixGuard.Instruction => p.1) := Primrec.fst
  have hk := Primrec.fst.comp (Primrec.fst.comp hp)
  have hs := Primrec.snd.comp (Primrec.fst.comp hp)
  have ht := Primrec.fst.comp (Primrec.snd (α := Environment) (β := PostfixGuard.Instruction))
  have hx := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd (α := Environment) (β := PostfixGuard.Instruction)))
  have hy := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd (α := Environment) (β := PostfixGuard.Instruction)))
  have args := hs.pair ((slotTag_primrec.comp hp hx).pair ((slotTag_primrec.comp hp hy).pair
    ((payloadSlot_primrec.comp hk hx).pair (payloadSlot_primrec.comp hk hy))))
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) (equalityCode_primrec.comp args)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) (lessCode_primrec.comp args)
      (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))

theorem translatedCode_primrec : Primrec₂ translatedCode :=
  Primrec.list_flatMap Primrec.snd
    (instructionCode_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

def environmentOf {s k c : Nat} (ci : Fin c → Fin s) (it : Compact.Tag s)
    (ot nt : Fin k → Compact.Tag s) : Environment :=
  ((k,s),(Compact.tagNumber it).val,List.ofFn (fun i => (Compact.tagNumber (ot i)).val),
    List.ofFn (fun i => (Compact.tagNumber (nt i)).val),List.ofFn (fun j => (ci j).val))

theorem payloadSlot_spec {k c : Nat} (t : Term k c) :
    payloadSlot k (PostfixGuard.slots t) = PostfixGuard.slots (Compact.payloadTerm t) := by
  cases t with
  | input => rfl
  | old i =>
    have h : 1+i.val ≤ k := by omega
    simp [payloadSlot,PostfixGuard.slots,Compact.payloadTerm,h]
    omega
  | new i =>
    have h1 : ¬1+k+i.val ≤ k := by omega
    have h2 : 1+k+i.val ≤ 2*k := by omega
    simp [payloadSlot,PostfixGuard.slots,Compact.payloadTerm,h1,h2]
    omega
  | constant i =>
    have h1 : ¬1+k+k+i.val ≤ k := by omega
    have h2 : ¬1+k+k+i.val ≤ 2*k := by omega
    simp [payloadSlot,PostfixGuard.slots,Compact.payloadTerm,h1,h2]

theorem slotTag_spec {s k c : Nat} (ci : Fin c → Fin s) (it : Compact.Tag s)
    (ot nt : Fin k → Compact.Tag s) (t : Term k c) :
    slotTag (environmentOf ci it ot nt) (PostfixGuard.slots t) =
      (Compact.tagNumber (Compact.termTag ci it ot nt t)).val := by
  cases t with
  | input => rfl
  | old i =>
    have h : 1+i.val ≤ k := by omega
    simp [slotTag,environmentOf,PostfixGuard.slots,Compact.termTag,h]
  | new i =>
    have h1 : ¬1+k+i.val ≤ k := by omega
    have h2 : 1+k+i.val ≤ 2*k := by omega
    have hj : 1+k+i.val-(1+k) = i.val := by omega
    simp [slotTag,environmentOf,PostfixGuard.slots,Compact.termTag,h1,h2,hj]
  | constant i =>
    have h1 : ¬1+k+k+i.val ≤ k := by omega
    have h2 : ¬1+k+k+i.val ≤ 2*k := by omega
    have hj : 1+k+k+i.val-(1+2*k) = i.val := by omega
    simp [slotTag,environmentOf,PostfixGuard.slots,Compact.termTag,Compact.tagNumber,h1,h2,hj]

theorem translatedCode_spec {s k c : Nat} (ci : Fin c → Fin s) (it : Compact.Tag s)
    (ot nt : Fin k → Compact.Tag s) (g : Guard k c) :
    translatedCode (environmentOf ci it ot nt) (PostfixGuard.compile PostfixGuard.slots g) =
      PostfixGuard.compile PostfixGuard.slots (Compact.translate ci it ot nt g) := by
  induction g with
  | truth => rfl
  | equal x y =>
    simp only [translatedCode,PostfixGuard.compile,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      instructionCode,ite_true,slotTag_spec]
    dsimp only [environmentOf]
    rw [payloadSlot_spec,payloadSlot_spec]
    exact equalityCode_spec _ _ _ _
  | less x y =>
    simp only [translatedCode,PostfixGuard.compile,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      instructionCode,show ¬(2 : Nat) = 1 by decide,ite_false,ite_true,slotTag_spec]
    dsimp only [environmentOf]
    rw [payloadSlot_spec,payloadSlot_spec]
    exact lessCode_spec _ _ _ _
  | neg g ih =>
    simp only [translatedCode,PostfixGuard.compile,List.flatMap_append]
    rw [← translatedCode,ih]
    rfl
  | conj g h ihg ihh =>
    simp only [translatedCode,PostfixGuard.compile,List.flatMap_append]
    rw [← translatedCode,ihg,← translatedCode,ihh]
    rfl

end RegisterAutomata.CompactWire
