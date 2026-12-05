import RegisterAutomata.Compact.CompactWireMetadata
import RegisterAutomata.Dense.DenseStream

namespace RegisterAutomata.CompactWire

/-- Arguments are register count, representative bound, and configuration index. -/
abbrev DenseArgs := Nat × Nat × Nat

def denseControl (v : DenseArgs) : Nat := v.2.2/(v.2.1+1)^v.1
def denseDigit (v : DenseArgs) (i : Nat) : Nat :=
  (v.2.2%(v.2.1+1)^v.1)/(v.2.1+1)^i%(v.2.1+1)
def denseValues (v : DenseArgs) : List Nat := (List.range v.1).map (denseDigit v)
def denseLetterSymbol (L x : Nat) : Nat := x/L
def denseLetterValue (L x : Nat) : Nat := x%L+1

theorem denseControl_primrec : Primrec denseControl := by
  have hb : Primrec (fun v : DenseArgs => v.2.1+1) :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)
  exact Primrec.nat_div.comp (Primrec.snd.comp Primrec.snd) (nat_pow_primrec.comp hb Primrec.fst)

theorem denseDigit_primrec : Primrec₂ denseDigit := by
  have hb : Primrec (fun v : DenseArgs × Nat => v.1.2.1+1) :=
    Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 1)
  have hk : Primrec (fun v : DenseArgs × Nat => v.1.1) := Primrec.fst.comp Primrec.fst
  have hz : Primrec (fun v : DenseArgs × Nat => v.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact Primrec.nat_mod.comp
    (Primrec.nat_div.comp (Primrec.nat_mod.comp hz (nat_pow_primrec.comp hb hk))
      (nat_pow_primrec.comp hb Primrec.snd)) hb

theorem denseValues_primrec : Primrec denseValues :=
  Primrec.list_map (Primrec.list_range.comp Primrec.fst) denseDigit_primrec

theorem denseLetterSymbol_primrec : Primrec₂ denseLetterSymbol :=
  Primrec.nat_div.comp Primrec.snd Primrec.fst

theorem denseLetterValue_primrec : Primrec₂ denseLetterValue :=
  Primrec.nat_add.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 1)

theorem denseControl_spec {q k L : Nat} (p : Fin (q*(L+1)^k)) :
    denseControl (k,L,p.val) = (DenseIndex.configurationEquiv q k L p).1.val := rfl

theorem valueOfIndex_rank {L : Nat} (i : Fin (L+1)) :
    (DenseIndex.valueOfIndex i).val = PostfixGuard.rankValue i.val := by
  simp only [DenseIndex.valueOfIndex,PostfixGuard.rankValue]
  split <;> rfl

theorem denseDigit_spec {q k L : Nat} (p : Fin (q*(L+1)^k)) (i : Fin k) :
    PostfixGuard.rankValue (denseDigit (k,L,p.val) i.val) =
      ((DenseIndex.configurationEquiv q k L p).2 i).val := by
  have he : denseDigit (k,L,p.val) i.val =
      (DenseIndex.indexOfValue ((DenseIndex.configurationEquiv q k L p).2 i)).val := by
    change _ = (DenseIndex.indexOfValue (DenseIndex.valueOfIndex _)).val
    rw [DenseIndex.index_value]
    rfl
  rw [he, ← valueOfIndex_rank, DenseIndex.value_index]

theorem denseValues_spec {q k L : Nat} (p : Fin (q*(L+1)^k)) :
    denseValues (k,L,p.val) = List.ofFn (fun i =>
      (DenseIndex.indexOfValue ((DenseIndex.configurationEquiv q k L p).2 i)).val) := by
  unfold denseValues
  rw [WireAutomaton.range_map_ofFn]
  congr 1
  funext i
  change _ = (DenseIndex.indexOfValue (DenseIndex.valueOfIndex _)).val
  rw [DenseIndex.index_value]
  rfl

theorem denseLetterSymbol_spec {a L : Nat} (x : Fin (a*L)) :
    denseLetterSymbol L x.val = (DenseStream.letterEquiv a L x).1.val := rfl

theorem denseLetterValue_spec {a L : Nat} (x : Fin (a*L)) :
    PostfixGuard.rankValue (denseLetterValue L x.val) =
      some (DenseStream.letterEquiv a L x).2.val := by
  simp only [PostfixGuard.rankValue,denseLetterValue,Nat.add_eq_zero_iff,one_ne_zero,and_false,if_false]
  rfl

end RegisterAutomata.CompactWire
