import RegisterAutomata.Atlas.AtlasDefs
import RegisterAutomata.Atlas.AtlasBridge
import RegisterAutomata.Atlas.DcPrim
import RegisterAutomata.Wire.Decidability

/-! (T2): a computable decider for universality, reading the atlas code. -/

namespace Dc

open AtlasA RegisterAutomata RegisterAutomata.WireAutomaton

theorem sc_inj {b c : ℤ} : sc b = sc c ↔ b = c := by
  constructor
  · intro h
    simp only [sc, Prod.mk.injEq, decide_eq_decide] at h
    rcases Int.natAbs_eq_natAbs_iff.mp h.2 with e | e
    · exact e
    · omega
  · rintro rfl; rfl

theorem idxOf_sc (c : ℤ) : ∀ l : List ℤ,
    @List.idxOf SC instBEqOfDecidableEq (sc c) (l.map sc) = l.idxOf c := by
  intro l
  induction l with
  | nil => rfl
  | cons b l ih =>
    have e : (@BEq.beq SC instBEqOfDecidableEq (sc b) (sc c)) = (b == c) := by
      show decide (sc b = sc c) = (b == c)
      rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, sc_inj]
    have h := @List.idxOf_cons SC (sc b) (l.map sc) (sc c) instBEqOfDecidableEq
    rw [List.map_cons, h, List.idxOf_cons, e, ih]

theorem resolve_term {k : ℕ} (rest : List ℤ) (t : RTerm k) :
    resolve k (rest.map sc) (rawTerm t) = PostfixGuard.slots (AtlasBridge.trTerm rest t) := by
  cases t with
  | datum => rfl
  | old i => rfl
  | new i => rfl
  | z c =>
    have e : ((false, 0) :: rest.map sc : List SC) = (0 :: rest).map sc := by simp [sc]
    simp only [rawTerm, resolve, Sum.elim_inr, AtlasBridge.trTerm, PostfixGuard.slots,
      AtlasBridge.cidx, e, idxOf_sc, List.length_map]

theorem compile_raw {k : ℕ} (rest : List ℤ) (φ : Fml (Option (Bool × RTerm k × RTerm k)))
    (hv : φ.all (fun _ => True) (fun _ => False)) :
    (rawProg φ).map (resolveI k (rest.map sc)) =
      PostfixGuard.compile PostfixGuard.slots (AtlasBridge.trGuard rest φ) := by
  induction φ with
  | atom p =>
    match p with
    | none => rfl
    | some (b, u, v) =>
      cases b <;>
        simp [rawProg, rawAtom, AtlasBridge.trGuard, AtlasBridge.trAtom, PostfixGuard.compile,
          resolveI, resolve_term]
  | neg f ih =>
    simp [rawProg, AtlasBridge.trGuard, PostfixGuard.compile, ih hv, resolveI, opI, resolve]
  | both f g ihf ihg =>
    simp only [Fml.all] at hv
    simp [rawProg, AtlasBridge.trGuard, PostfixGuard.compile, ihf hv.1, ihg hv.2, resolveI, opI,
      resolve]
  | ex i f _ => exact absurd hv.1 id

theorem consts_eq (r : List ℤ) :
    List.ofFn (fun j : Fin (r.length + 1) => signedConstant (AtlasBridge.cval r j)) =
      ((false, 0) :: r.map sc) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  cases i with
  | zero => simp [AtlasBridge.cval, signedConstant]
  | succ i => simp [AtlasBridge.cval, signedConstant, sc]

section
variable {a n k : ℕ} (A : RegAut a n k)

/-- The bits of the transition table. -/
def tcode : List Bool :=
  (List.ofFn fun i => (List.ofFn fun l => (List.ofFn fun j =>
    (A.table i l j).code guardByte).flatten).flatten).flatten

def tval (i : Fin n) (l : Fin a) (j : Fin n) : FV :=
  (rawProg (A.table i l j), (AtlasBridge.gconsts (A.table i l j)).map sc)

theorem code_eq : A.code = codeNat a ++ (codeNat n ++ (codeNat k ++ (codeNat A.start.val ++
    (List.ofFn A.final ++ tcode A)))) := by
  simp [RegAut.code, tcode]

theorem tblOf_eq : tblOf A.code a n k (tcode A).length =
    List.ofFn fun i => List.ofFn fun l => List.ofFn fun j => tval A i l j := by
  have hs : tcode A ++ [] <:+ A.code := by
    rw [List.append_nil, code_eq]
    exact (List.suffix_append _ _).trans ((List.suffix_append _ _).trans
      ((List.suffix_append _ _).trans ((List.suffix_append _ _).trans
        ((List.suffix_append _ _).trans (List.suffix_refl _)))))
  have h := parseMany_spec _ A.code n _ (fun i => List.ofFn fun l => List.ofFn fun j => tval A i l j)
    (fun i t hi => parseMany_spec _ A.code a _ (fun l => List.ofFn fun j => tval A i l j)
      (fun l t' hl => parseMany_spec _ A.code n _ (fun j => tval A i l j)
        (fun j t'' hj => pf_spec A.code k (A.table i l j) (A.valid i l j) t'' hj) t' hl) t hi)
    [] hs
  rw [List.append_nil] at h
  unfold tblOf
  rw [← tcode] at h
  rw [h]

theorem restOf_eq : restOf (List.ofFn fun i => List.ofFn fun l => List.ofFn fun j => tval A i l j) =
    (AtlasBridge.allConsts A).map sc := by
  simp [restOf, AtlasBridge.allConsts, tval, List.ofFn_eq_map, List.flatMap_map, List.map_flatMap]

theorem decode_spec (ha : 0 < a) : decode A.code = integerWire (AtlasBridge.trInput A ha) := by
  have h1 : readNat A.code = (a, codeNat n ++ (codeNat k ++ (codeNat A.start.val ++
      (List.ofFn A.final ++ tcode A)))) := by rw [code_eq, readNat_codeNat]
  have h2 : readNat (codeNat n ++ (codeNat k ++ (codeNat A.start.val ++
      (List.ofFn A.final ++ tcode A)))) = (n, codeNat k ++ (codeNat A.start.val ++
      (List.ofFn A.final ++ tcode A))) := readNat_codeNat _ _
  have h3 : readNat (codeNat k ++ (codeNat A.start.val ++ (List.ofFn A.final ++ tcode A))) =
      (k, codeNat A.start.val ++ (List.ofFn A.final ++ tcode A)) := readNat_codeNat _ _
  have h4 : readNat (codeNat A.start.val ++ (List.ofFn A.final ++ tcode A)) =
      (A.start.val, List.ofFn A.final ++ tcode A) := readNat_codeNat _ _
  have ht : (List.ofFn A.final ++ tcode A).take n = List.ofFn A.final := by simp
  have hd : (List.ofFn A.final ++ tcode A).drop n = tcode A := by simp
  unfold decode
  simp only [h1, h2, h3, h4, ht, hd, tblOf_eq]
  unfold finish
  rw [restOf_eq]
  simp only [integerWire, sourceConstants, AtlasBridge.trInput, encodeSource, encodeTable,
    AtlasBridge.trAut]
  rw [consts_eq]
  simp only [List.map_ofFn, Function.comp_def, tval, compile_raw _ _ (A.valid _ _ _)]

end

end Dc

open Dc in
theorem atlas_decider_computable : ∃ g : List Bool → Bool, Computable g ∧
    ∀ (a n k : Nat) (A : AtlasA.RegAut a n k), 0 < a →
      (∀ w p q, A.run w p → A.run w q → p = q) →
      (g A.code = true ↔ ∀ w, ∃ p, A.run w p) := by
  obtain ⟨f, -, hf, hcorr, -⟩ := RegisterAutomata.WireAutomaton.universality_decidability
  refine ⟨fun x => f (Encodable.encode (decode x)),
    hf.comp (Primrec.encode.comp decode_primrec).to_comp, ?_⟩
  intro a n k A ha hu
  simp only [decode_spec A ha]
  rw [hcorr _ ((AtlasBridge.unambiguous_iff_input A ha).mpr hu)]
  exact AtlasBridge.universal_iff_input A ha
