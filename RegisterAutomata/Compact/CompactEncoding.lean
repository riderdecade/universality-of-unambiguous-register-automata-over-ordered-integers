import RegisterAutomata.Compact.CompactAutomaton

namespace RegisterAutomata.Compact
attribute [local instance] Dense.valueLT

abbrev Data (l : Int) (s : Nat) := {z : Rat // CoreDomain l (upper l s) z}
abbrev Code (s : Nat) (anchor : Rat) := {z : Tag s × Rat // Canonical anchor z.1 z.2}

def decode {s : Nat} (l : Int) (anchor : Rat) (z : Code s anchor) : Data l s :=
  ⟨realValue l anchor z.val.1 z.val.2, real_mem_coreDomain l anchor _ _ z.property⟩

theorem decode_bijective {s : Nat} (hs : 0 < s) (l : Int) (anchor : Rat) :
    Function.Bijective (decode (s := s) l anchor) := by
  constructor
  · intro x y h
    obtain ⟨ht,hv⟩ := canonical_injective hs l anchor _ _ _ _ x.property y.property
      (congrArg Subtype.val h)
    exact Subtype.ext (Prod.ext ht hv)
  · intro z
    obtain ⟨t,x,hc,he⟩ := canonical_surjective hs l anchor z.val z.property
    exact ⟨⟨(t,x),hc⟩,Subtype.ext he⟩

noncomputable def codeEquiv {s : Nat} (hs : 0 < s) (l : Int) (anchor : Rat) :
    Data l s ≃ Code s anchor := (Equiv.ofBijective (decode l anchor) (decode_bijective hs l anchor)).symm

@[simp] theorem decode_code {s : Nat} (hs : 0 < s) (l : Int) (anchor : Rat) (z : Data l s) :
    decode l anchor (codeEquiv hs l anchor z) = z :=
  (codeEquiv hs l anchor).symm_apply_apply z

@[simp] theorem code_decode {s : Nat} (hs : 0 < s) (l : Int) (anchor : Rat) (z : Code s anchor) :
    codeEquiv hs l anchor (decode l anchor z) = z :=
  (codeEquiv hs l anchor).apply_symm_apply z

@[simp] theorem code_value {s : Nat} (hs : 0 < s) (l : Int) (anchor : Rat) (z : Data l s) :
    realValue l anchor (codeEquiv hs l anchor z).val.1 (codeEquiv hs l anchor z).val.2 = z.val :=
  congrArg Subtype.val (decode_code hs l anchor z)

def corePoint {s : Nat} (l : Int) (i : Fin s) : Data l s :=
  decode l 0 ⟨(.core i,0),rfl⟩

@[simp] theorem corePoint_val {s : Nat} (l : Int) (i : Fin s) :
    (corePoint l i).val = (l : Rat) + i.val := rfl

@[simp] theorem code_corePoint {s : Nat} (hs : 0 < s) (l : Int) (anchor : Rat) (i : Fin s) :
    codeEquiv hs l anchor (corePoint l i) = ⟨(.core i,anchor),rfl⟩ := by
  apply (codeEquiv hs l anchor).symm.injective
  change decode l anchor (codeEquiv hs l anchor (corePoint l i)) = _
  rw [decode_code]
  rfl

noncomputable def encodeConfiguration {q k s : Nat} (hs : 0 < s) (l : Int) (anchor : Rat)
    (v : Configuration (Data l s) q k) : Configuration Dense.Value (simCount q k s+1) (k+1) :=
  (simState (v.1, fun i => (codeEquiv hs l anchor (v.2 i)).val.1),
    packSome anchor (fun i => (codeEquiv hs l anchor (v.2 i)).val.2))

noncomputable def encodeLetter {a s : Nat} (hs : 0 < s) (l : Int) (anchor : Rat)
    (x : Letter (Data l s) a) : Letter Rat (inputCount a s+1) :=
  (taggedLetter (x.1,(codeEquiv hs l anchor x.2).val.1), (codeEquiv hs l anchor x.2).val.2)

theorem stateData_some {q k s : Nat} (p : Fin (simCount q k s+1)) (d : SimData q k s)
    (h : stateData p = some d) : p = simState d := by
  revert h
  refine Fin.cases ?_ (fun j => ?_) p
  · intro h; simp at h
  · intro h
    change some ((simCodec q k s).symm j |>.1,
      fun i => tagOfNumber (((simCodec q k s).symm j).2 i)) = some d at h
    have hd := Option.some.inj h
    rw [← hd]
    unfold simState
    congr 1
    have hf : (fun i => tagNumber (tagOfNumber (((simCodec q k s).symm j).2 i))) =
        ((simCodec q k s).symm j).2 := by
      funext i; exact (tagEquiv s).right_inv _
    rw [hf]
    exact ((simCodec q k s).apply_symm_apply j).symm

theorem encodeConfiguration_injective {q k s : Nat} (hs : 0 < s) (l : Int) (anchor : Rat) :
    Function.Injective (encodeConfiguration (q := q) (k := k) hs l anchor) := by
  intro v w h
  have hd := congrArg (fun z => stateData z.1) h
  simp only [encodeConfiguration, stateData_simState, Option.some.injEq, Prod.mk.injEq] at hd
  refine Prod.ext hd.1 ?_
  funext i
  apply (codeEquiv hs l anchor).injective
  apply Subtype.ext
  refine Prod.ext (congrFun hd.2 i) ?_
  have hv := congrArg (fun z => z.2 i.succ) h
  exact Option.some.inj hv

theorem encode_decoded {q k s : Nat} (hs : 0 < s) (l : Int) (anchor : Rat)
    (d : SimData q k s) (p : Fin k → Rat) (hc : ∀ i, Canonical anchor (d.2 i) (p i)) :
    encodeConfiguration hs l anchor (d.1,fun i => decode l anchor ⟨(d.2 i,p i),hc i⟩) =
      (simState d,packSome anchor p) := by
  simp [encodeConfiguration]

theorem good_at_anchor {q k s : Nat} (hs : 0 < s) (l : Int) (anchor : Rat)
    (v : Configuration Dense.Value (simCount q k s+1) (k+1))
    (hg : GoodConfiguration v) (ha : v.2 0 = some anchor) :
    ∃ t : Configuration (Data l s) q k, v = encodeConfiguration hs l anchor t := by
  obtain ⟨d,b,p,hd,hp,hc⟩ := hg
  have hb : b = anchor := by simpa only [hp,packSome,pack,Fin.cases_zero,Option.some.injEq] using ha
  subst b
  refine ⟨(d.1,fun i => decode l anchor ⟨(d.2 i,p i),hc i⟩), ?_⟩
  rw [encode_decoded]
  exact Prod.ext (stateData_some v.1 d hd) hp

end RegisterAutomata.Compact
