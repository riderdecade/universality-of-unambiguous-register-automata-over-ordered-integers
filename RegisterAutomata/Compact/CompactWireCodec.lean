import RegisterAutomata.Compact.CompactArithmetic
import RegisterAutomata.Wire.WireAutomaton

namespace RegisterAutomata.CompactWire

@[simp] theorem tag_encode_decode {s : Nat} (i : Fin (s+2)) :
    Compact.tagNumber (Compact.tagOfNumber i) = i := (Compact.tagEquiv s).right_inv i

theorem nat_pow_primrec : Primrec₂ (fun b e : Nat => b^e) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

abbrev StateArgs := Nat × Nat × Nat
/-- Arguments k,s,p; p=0 is the prefix state and is decoded separately. -/
def stateControl (v : StateArgs) : Nat := (v.2.2-1)/(v.2.1+2)^v.1
def stateDigit (v : StateArgs) (i : Nat) : Nat :=
  ((v.2.2-1) % (v.2.1+2)^v.1) / (v.2.1+2)^i % (v.2.1+2)
def letterSymbol (s x : Nat) : Nat := (x-1)/(s+2)
def letterTag (s x : Nat) : Nat := (x-1)%(s+2)

theorem stateControl_primrec : Primrec stateControl := by
  exact Primrec.nat_div.comp
    (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1))
    (nat_pow_primrec.comp
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2)) Primrec.fst)

theorem stateDigit_primrec : Primrec₂ stateDigit := by
  have hk : Primrec (fun p : StateArgs × Nat => p.1.1) := Primrec.fst.comp Primrec.fst
  have hs : Primrec (fun p : StateArgs × Nat => p.1.2.1+2) :=
    Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 2)
  have hn : Primrec (fun p : StateArgs × Nat => p.1.2.2-1) :=
    Primrec.nat_sub.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 1)
  exact Primrec.nat_mod.comp
    (Primrec.nat_div.comp (Primrec.nat_mod.comp hn (nat_pow_primrec.comp hs hk))
      (nat_pow_primrec.comp hs Primrec.snd)) hs

theorem letterSymbol_primrec : Primrec₂ letterSymbol :=
  Primrec.nat_div.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))
    (Primrec.nat_add.comp Primrec.fst (Primrec.const 2))
theorem letterTag_primrec : Primrec₂ letterTag :=
  Primrec.nat_mod.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))
    (Primrec.nat_add.comp Primrec.fst (Primrec.const 2))

theorem sim_control {q k s : Nat} (j : Fin (Compact.simCount q k s)) :
    ((Compact.executableSimCodec q k s).symm j).1.val = j.val / (s+2)^k := rfl

theorem sim_digit {q k s : Nat} (j : Fin (Compact.simCount q k s)) (i : Fin k) :
    (((Compact.executableSimCodec q k s).symm j).2 i).val =
      (j.val % (s+2)^k) / (s+2)^i.val % (s+2) := rfl

theorem input_symbol {a s : Nat} (j : Fin (Compact.inputCount a s)) :
    ((Compact.executableInputCodec a s).symm j).1.val = j.val/(s+2) := rfl
theorem input_tag {a s : Nat} (j : Fin (Compact.inputCount a s)) :
    ((Compact.executableInputCodec a s).symm j).2.val = j.val%(s+2) := rfl

theorem state_decode {q k s : Nat} (p : Fin (Compact.simCount q k s+1))
    (d : Compact.SimData q k s) (h : Compact.executableStateData p = some d) :
    d.1.val = stateControl (k,s,p.val) ∧
      ∀ i, (Compact.tagNumber (d.2 i)).val = stateDigit (k,s,p.val) i.val := by
  induction p using Fin.cases with
  | zero => simp [Compact.executableStateData] at h
  | succ j =>
    simp only [Compact.executableStateData,Fin.cases_succ,Option.some.injEq] at h
    rw [← h]
    constructor
    · simpa only [stateControl,Fin.val_succ,Nat.add_sub_cancel] using sim_control j
    · intro i
      simp only [stateDigit,Fin.val_succ,Nat.add_sub_cancel,tag_encode_decode]
      exact sim_digit j i

theorem letter_decode {a s : Nat} (x : Fin (Compact.inputCount a s+1))
    (d : Compact.InputData a s) (h : Compact.executableLetterData x = some d) :
    d.1.val = letterSymbol s x.val ∧ (Compact.tagNumber d.2).val = letterTag s x.val := by
  induction x using Fin.cases with
  | zero => simp [Compact.executableLetterData] at h
  | succ j =>
    simp only [Compact.executableLetterData,Fin.cases_succ,Option.some.injEq] at h
    rw [← h]
    constructor
    · simpa only [letterSymbol,Fin.val_succ,Nat.add_sub_cancel] using input_symbol j
    · simp only [letterTag,Fin.val_succ,Nat.add_sub_cancel,tag_encode_decode]
      exact input_tag j

theorem arithmetic_state_decode {q k s : Nat} (p : Fin (q*(s+2)^k+1))
    (d : Compact.SimData q k s)
    (h : Compact.executableStateData (Compact.arithmeticControl q k s p) = some d) :
    d.1.val = stateControl (k,s,p.val) ∧
      ∀ i, (Compact.tagNumber (d.2 i)).val = stateDigit (k,s,p.val) i.val :=
  state_decode _ d h

theorem arithmetic_letter_decode {a s : Nat} (x : Fin (a*(s+2)+1))
    (d : Compact.InputData a s)
    (h : Compact.executableLetterData (Compact.arithmeticLetter a s x) = some d) :
    d.1.val = letterSymbol s x.val ∧ (Compact.tagNumber d.2).val = letterTag s x.val :=
  letter_decode _ d h

end RegisterAutomata.CompactWire
