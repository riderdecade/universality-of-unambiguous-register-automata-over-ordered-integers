import RegisterAutomata.Compact.CompactWireCodec
import RegisterAutomata.Wire.WireGuardPrograms

namespace RegisterAutomata.CompactWire
open WireAutomaton

abbrev AtomArgs := Nat × Nat × Nat × Nat × Nat
/-- s, first tag, second tag, first payload slot, second payload slot. -/
def equalityCode (p : AtomArgs) : Program :=
  if p.2.1 = p.2.2.1 then
    if p.2.1 = 0 ∨ p.2.1 = p.1+1 then eqCode p.2.2.2.1 p.2.2.2.2 else truthCode
  else falseCode
def lessCode (p : AtomArgs) : Program :=
  if p.2.1 = p.2.2.1 then
    if p.2.1 = 0 ∨ p.2.1 = p.1+1 then ltCode p.2.2.2.1 p.2.2.2.2 else falseCode
  else if p.2.1 < p.2.2.1 then truthCode else falseCode
def canonicalCode (p : Nat × Nat × Nat) : Program :=
  if p.2.1 = 0 then ltCode p.2.2 1
  else if p.2.1 = p.1+1 then ltCode 1 p.2.2 else eqCode p.2.2 1

theorem equalityCode_primrec : Primrec equalityCode := by
  have hs : Primrec (fun p : AtomArgs => p.1+1) := Primrec.nat_add.comp Primrec.fst (Primrec.const 1)
  have ha : Primrec (fun p : AtomArgs => p.2.1) := Primrec.fst.comp Primrec.snd
  have hb : Primrec (fun p : AtomArgs => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hx : Primrec (fun p : AtomArgs => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hy : Primrec (fun p : AtomArgs => p.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.ite (Primrec.eq.comp ha hb)
    (Primrec.ite ((Primrec.eq.comp ha (Primrec.const 0)).or (Primrec.eq.comp ha hs))
      (eqCode_primrec.comp hx hy) (Primrec.const truthCode)) (Primrec.const falseCode)

theorem lessCode_primrec : Primrec lessCode := by
  have hs : Primrec (fun p : AtomArgs => p.1+1) := Primrec.nat_add.comp Primrec.fst (Primrec.const 1)
  have ha : Primrec (fun p : AtomArgs => p.2.1) := Primrec.fst.comp Primrec.snd
  have hb : Primrec (fun p : AtomArgs => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hx : Primrec (fun p : AtomArgs => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hy : Primrec (fun p : AtomArgs => p.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.ite (Primrec.eq.comp ha hb)
    (Primrec.ite ((Primrec.eq.comp ha (Primrec.const 0)).or (Primrec.eq.comp ha hs))
      (ltCode_primrec.comp hx hy) (Primrec.const falseCode))
    (Primrec.ite (Primrec.nat_lt.comp ha hb) (Primrec.const truthCode) (Primrec.const falseCode))

theorem canonicalCode_primrec : Primrec canonicalCode := by
  have hs : Primrec (fun p : Nat × Nat × Nat => p.1+1) := Primrec.nat_add.comp Primrec.fst (Primrec.const 1)
  have ht : Primrec (fun p : Nat × Nat × Nat => p.2.1) := Primrec.fst.comp Primrec.snd
  have hx : Primrec (fun p : Nat × Nat × Nat => p.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 0))
    (ltCode_primrec.comp hx (Primrec.const 1))
    (Primrec.ite (Primrec.eq.comp ht hs) (ltCode_primrec.comp (Primrec.const 1) hx)
      (eqCode_primrec.comp hx (Primrec.const 1)))

theorem equalityCode_spec {s k : Nat} (a b : Compact.Tag s) (x y : Term k 0) :
    equalityCode (s,(Compact.tagNumber a).val,(Compact.tagNumber b).val,
      PostfixGuard.slots x,PostfixGuard.slots y) =
      PostfixGuard.compile PostfixGuard.slots (Compact.equalityGuard a b x y) := by
  cases a <;> cases b <;>
    simp [equalityCode,Compact.tagNumber,Compact.equalityGuard,Compact.booleanGuard,
      PostfixGuard.compile,truthCode,falseCode,negCode,eqCode,Fin.ext_iff]
  all_goals try omega
  all_goals split_ifs <;> (try simp_all only [PostfixGuard.compile]) <;> first | rfl | omega

theorem lessCode_spec {s k : Nat} (a b : Compact.Tag s) (x y : Term k 0) :
    lessCode (s,(Compact.tagNumber a).val,(Compact.tagNumber b).val,
      PostfixGuard.slots x,PostfixGuard.slots y) =
      PostfixGuard.compile PostfixGuard.slots (Compact.lessGuard a b x y) := by
  cases a <;> cases b <;>
    simp [lessCode,Compact.tagNumber,Compact.lessGuard,Compact.booleanGuard,
      PostfixGuard.compile,truthCode,falseCode,negCode,ltCode,Fin.lt_def,-Fin.val_fin_lt]
  all_goals try omega
  all_goals split_ifs <;> (try simp_all only [PostfixGuard.compile]) <;> first | rfl | omega

theorem canonicalCode_spec {s k : Nat} (a : Compact.Tag s) (x : Term (k+1) 0) :
    canonicalCode (s,(Compact.tagNumber a).val,PostfixGuard.slots x) =
      PostfixGuard.compile PostfixGuard.slots (Compact.canonicalGuard a x) := by
  cases a <;> simp [canonicalCode,Compact.tagNumber,Compact.canonicalGuard,
    PostfixGuard.compile,PostfixGuard.slots,eqCode,ltCode]
  omega

end RegisterAutomata.CompactWire
