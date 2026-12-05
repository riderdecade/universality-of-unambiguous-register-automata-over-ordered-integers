import RegisterAutomata.Atlas.DcBasic
import RegisterAutomata.Atlas.AtlasBridge

/-! The parser for guards and its specification on codes of guards. -/

namespace Dc

open AtlasA

abbrev SC := Bool × ℕ
abbrev Slot := ℕ ⊕ SC
abbrev RI := ℕ × Slot × Slot
abbrev FV := List RI × List SC
abbrev FR := FV × ℕ

def sc (z : ℤ) : SC := (decide (z < 0), z.natAbs)

def readInt (s : List Bool) : SC × List Bool :=
  ((s.headD false, (readNat s.tail).1), (readNat s.tail).2)

def readTerm (k : ℕ) (s : List Bool) : Slot × List Bool :=
  bif (readNat s).1 == 0 then (Sum.inl 0, (readNat s).2)
  else bif (readNat s).1 == 1 then (Sum.inl (1 + (readNat (readNat s).2).1), (readNat (readNat s).2).2)
  else bif (readNat s).1 == 2 then
    (Sum.inl (1 + k + (readNat (readNat s).2).1), (readNat (readNat s).2).2)
  else (Sum.inr (readInt (readNat s).2).1, (readInt (readNat s).2).2)

def slotConsts (s : Slot) : List SC := Sum.elim (fun _ => []) (fun c => [c]) s

def opI (o : ℕ) : RI := (o, Sum.inl 0, Sum.inl 0)

def atomOf (b : Bool) (u : Slot × List Bool) (v : Slot × List Bool) : FR :=
  (([(bif b then 2 else 1, u.1, v.1)], slotConsts u.1 ++ slotConsts v.1), v.2.length)

/-- Parse a `guardByte` (the part after the two tag bits of an atom). -/
def parseAtom (k : ℕ) (s : List Bool) : FR :=
  bif s.headD false then
    atomOf (s.tail.headD false) (readTerm k (s.drop 2)) (readTerm k (readTerm k (s.drop 2)).2)
  else (([opI 0], []), s.tail.length)

def dflt : FR := (([], []), 0)

def bothOf (r1 r2 : FR) : FR := ((r1.1.1 ++ r2.1.1 ++ [opI 4], r1.1.2 ++ r2.1.2), r2.2)
def negOf (r : FR) : FR := ((r.1.1 ++ [opI 3], r.1.2), r.2)

/-- One step of the parser: `l` holds the results for the suffixes of `x` of length
`< l.length`; we parse the suffix of length `l.length`. -/
def fstep (x : List Bool) (k : ℕ) (l : List FR) : FR :=
  bif (x.drop (x.length - l.length)).headD false then
    bothOf (l.getD (l.length - 2) dflt) (l.getD (l.getD (l.length - 2) dflt).2 dflt)
  else bif (x.drop (x.length - l.length)).tail.headD false then
    negOf (l.getD (l.length - 2) dflt)
  else parseAtom k ((x.drop (x.length - l.length)).drop 2)

def tbl (x : List Bool) (k : ℕ) : ℕ → List FR
  | 0 => []
  | m + 1 => tbl x k m ++ [fstep x k (tbl x k m)]

/-- The parse of the suffix of `x` of length `m`. -/
def pf (x : List Bool) (k m : ℕ) : FR := fstep x k (tbl x k m)

theorem tbl_eq (x : List Bool) (k : ℕ) : ∀ m, tbl x k m = (List.range m).map (pf x k) := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => rw [tbl, List.range_succ, List.map_append, ← ih]; rfl

theorem pf_unfold (x : List Bool) (k m : ℕ) :
    pf x k m = fstep x k ((List.range m).map (pf x k)) := by
  rw [pf, tbl_eq]

theorem look {β} (h : ℕ → β) (d : β) {i m : ℕ} (hi : i < m) :
    ((List.range m).map h).getD i d = h i := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! Specification. -/

def rawTerm {k : ℕ} : RTerm k → Slot
  | .datum => Sum.inl 0
  | .old i => Sum.inl (1 + i.val)
  | .new i => Sum.inl (1 + k + i.val)
  | .z c => Sum.inr (sc c)

def rawAtom {k : ℕ} : Option (Bool × RTerm k × RTerm k) → List RI
  | none => [opI 0]
  | some (b, u, v) => [(bif b then 2 else 1, rawTerm u, rawTerm v)]

def rawProg {k : ℕ} : Fml (Option (Bool × RTerm k × RTerm k)) → List RI
  | .atom p => rawAtom p
  | .neg f => rawProg f ++ [opI 3]
  | .both f g => rawProg f ++ rawProg g ++ [opI 4]
  | .ex _ _ => []

theorem readTerm_spec {k : ℕ} (t : RTerm k) (u : List Bool) :
    readTerm k (t.code ++ u) = (rawTerm t, u) := by
  cases t with
  | datum => simp [readTerm, RTerm.code, rawTerm, readNat_codeNat]
  | old i => simp [readTerm, RTerm.code, rawTerm, readNat_codeNat]
  | new i => simp [readTerm, RTerm.code, rawTerm, readNat_codeNat]
  | z c => simp [readTerm, RTerm.code, rawTerm, readNat_codeNat, intCode, readInt, sc]

theorem slotConsts_rawTerm {k : ℕ} (t : RTerm k) :
    slotConsts (rawTerm t) = (AtlasBridge.termConsts t).map sc := by
  cases t <;> rfl

theorem parseAtom_spec {k : ℕ} (p : Option (Bool × RTerm k × RTerm k)) (u : List Bool) :
    parseAtom k (guardByte p ++ u) = ((rawAtom p, (AtlasBridge.atomConsts p).map sc), u.length) := by
  match p with
  | none => simp [parseAtom, guardByte, rawAtom, AtlasBridge.atomConsts]
  | some (b, s, t) =>
    simp only [parseAtom, guardByte, List.cons_append, List.nil_append, List.headD_cons,
      List.tail_cons, cond_true, List.drop_succ_cons, List.drop_zero, List.append_assoc,
      readTerm_spec, atomOf, rawAtom, AtlasBridge.atomConsts, List.map_append,
      slotConsts_rawTerm]

theorem drop_sfx {l x : List Bool} (h : l <:+ x) : x.drop (x.length - l.length) = l := by
  obtain ⟨t, rfl⟩ := h
  simp

theorem sfx_right {a b x : List Bool} (h : a ++ b <:+ x) : b <:+ x :=
  (List.suffix_append a b).trans h

theorem pf_spec (x : List Bool) (k : ℕ) (φ : Fml (Option (Bool × RTerm k × RTerm k)))
    (hv : φ.all (fun _ => True) (fun _ => False)) :
    ∀ t, φ.code guardByte ++ t <:+ x →
      pf x k (φ.code guardByte ++ t).length =
        ((rawProg φ, (AtlasBridge.gconsts φ).map sc), t.length) := by
  induction φ with
  | atom p =>
    intro t ht
    rw [pf_unfold, fstep]
    simp only [List.length_map, List.length_range, drop_sfx ht]
    simp only [Fml.code, List.cons_append, List.nil_append, List.headD_cons, List.tail_cons,
      cond_false, List.drop_succ_cons, List.drop_zero, parseAtom_spec, rawProg,
      AtlasBridge.gconsts]
  | neg f ih =>
    intro t ht
    have ht' : f.code guardByte ++ t <:+ x := by
      simp only [Fml.code, List.append_assoc] at ht; exact sfx_right ht
    rw [pf_unfold, fstep]
    simp only [List.length_map, List.length_range, drop_sfx ht]
    have hl : (Fml.code guardByte f.neg ++ t).length - 2 = (f.code guardByte ++ t).length := by
      simp [Fml.code]
    rw [hl, look _ _ (by simp [Fml.code]; omega), ih hv t ht']
    simp [Fml.code, negOf, rawProg, AtlasBridge.gconsts]
  | both f g ihf ihg =>
    intro t ht
    simp only [Fml.all] at hv
    have hg' : g.code guardByte ++ t <:+ x := by
      simp only [Fml.code, List.append_assoc] at ht; exact sfx_right (sfx_right ht)
    have hf' : f.code guardByte ++ (g.code guardByte ++ t) <:+ x := by
      simp only [Fml.code, List.append_assoc] at ht; exact sfx_right ht
    rw [pf_unfold, fstep]
    simp only [List.length_map, List.length_range, drop_sfx ht]
    have hl : (Fml.code guardByte (f.both g) ++ t).length - 2 =
        (f.code guardByte ++ (g.code guardByte ++ t)).length := by
      simp only [Fml.code, List.length_append, List.length_cons, List.length_nil]; omega
    rw [hl, look _ _ (by simp [Fml.code]; omega), ihf hv.1 _ hf']
    simp only
    rw [look _ _ (by simp [Fml.code]; omega), ihg hv.2 t hg']
    simp [Fml.code, bothOf, rawProg, AtlasBridge.gconsts]
  | ex i f _ => exact absurd hv.1 id

/-! Parsing a fixed number of items one after the other. -/

def parseMany {β} (p : ℕ → β × ℕ) (q m : ℕ) : List β × ℕ :=
  (List.range q).foldl (fun st _ => (st.1 ++ [(p st.2).1], (p st.2).2)) ([], m)

theorem parseMany_spec {β} (p : ℕ → β × ℕ) (x : List Bool) : ∀ (q : ℕ)
    (code : Fin q → List Bool) (val : Fin q → β),
    (∀ j t, code j ++ t <:+ x → p (code j ++ t).length = (val j, t.length)) →
    ∀ t, (List.ofFn code).flatten ++ t <:+ x →
      parseMany p q ((List.ofFn code).flatten ++ t).length = (List.ofFn val, t.length) := by
  intro q
  induction q with
  | zero => intro code val _ t _; simp [parseMany]
  | succ q ih =>
    intro code val hp t ht
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton,
      List.append_assoc] at ht ⊢
    have h1 := ih (fun j => code j.castSucc) (fun j => val j.castSucc)
      (fun j t' h => hp j.castSucc t' h) _ ht
    unfold parseMany at h1 ⊢
    rw [List.range_succ, List.foldl_append, h1]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hp (Fin.last q) t (sfx_right ht)]
    rw [List.ofFn_succ', List.concat_eq_append]

end Dc
