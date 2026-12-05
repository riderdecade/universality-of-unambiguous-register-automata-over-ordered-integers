import RegisterAutomata.Wire.WireGuardPrograms

namespace RegisterAutomata.WireAutomaton

def domainCode (s slot : Nat) : Program :=
  orCode (ltCode slot 1)
    (orCode (ltCode (1+(s-1)) slot)
      (anyCodes ((List.range s).map fun i => eqCode slot (1+i))))

def freezeCode (s k : Nat) : Program :=
  allCodes ((List.range s).map fun i => eqCode (1+(s+k)+i) (1+i))

def newDomainsCode (s k : Nat) : Program :=
  allCodes ((List.range k).map fun i => domainCode s (1+(s+k)+(s+i)))

theorem domainCode_primrec : Primrec₂ domainCode := by
  have he : Primrec₂ (fun (p : Nat × Nat) (i : Nat) => eqCode p.2 (1+i)) :=
    eqCode_primrec.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.nat_add.comp (Primrec.const 1) Primrec.snd)
  have hall := anyCodes_primrec.comp
    (Primrec.list_map (Primrec.list_range.comp Primrec.fst) he)
  have hlast : Primrec (fun p : Nat × Nat => 1+(p.1-1)) :=
    Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))
  exact orCode_primrec.comp (ltCode_primrec.comp Primrec.snd (Primrec.const 1))
    (orCode_primrec.comp (ltCode_primrec.comp hlast Primrec.snd) hall)

theorem freezeCode_primrec : Primrec₂ freezeCode := by
  have he : Primrec₂ (fun (p : Nat × Nat) (i : Nat) => eqCode (1+(p.1+p.2)+i) (1+i)) :=
    eqCode_primrec.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 1)
          (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)))
        Primrec.snd)
      (Primrec.nat_add.comp (Primrec.const 1) Primrec.snd)
  exact allCodes_primrec.comp (Primrec.list_map (Primrec.list_range.comp Primrec.fst) he)

theorem newDomainsCode_primrec : Primrec₂ newDomainsCode := by
  have he : Primrec₂ (fun (p : Nat × Nat) (i : Nat) => domainCode p.1 (1+(p.1+p.2)+(p.1+i))) :=
    domainCode_primrec.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 1)
          (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)))
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
  exact allCodes_primrec.comp (Primrec.list_map (Primrec.list_range.comp Primrec.snd) he)

theorem domainCode_spec {s k c : Nat} (spec : Prefix.CoreSpec s c) (t : Term (s+k) 0) :
    domainCode s (PostfixGuard.slots t) =
      PostfixGuard.compile PostfixGuard.slots (Prefix.domainGuard spec t) := by
  unfold domainCode Prefix.domainGuard
  rw [range_map_ofFn]
  have he : (fun i : Fin s => eqCode (PostfixGuard.slots t) (1+i.val)) =
      (fun i : Fin s => PostfixGuard.compile PostfixGuard.slots
        (Guard.equal t (.old (Prefix.anchorIndex i)))) := rfl
  rw [he,code_any]
  change orCode
    (PostfixGuard.compile PostfixGuard.slots (.less t (.old (Prefix.anchorIndex ⟨0,spec.positive⟩))))
    (orCode (PostfixGuard.compile PostfixGuard.slots
      (.less (.old (Prefix.anchorIndex ⟨s-1,by have := spec.positive; omega⟩)) t)) _) = _
  rw [code_or,code_or]

theorem freezeCode_spec {s k : Nat} :
    freezeCode s k = PostfixGuard.compile PostfixGuard.slots (Prefix.freezeAnchors (s := s) (k := k)) := by
  unfold freezeCode Prefix.freezeAnchors
  rw [range_map_ofFn]
  exact code_all (fun i : Fin s => Guard.equal
    (Term.new (Prefix.anchorIndex (k := k) i)) (Term.old (Prefix.anchorIndex i)))

theorem newDomainsCode_spec {s k c : Nat} (spec : Prefix.CoreSpec s c) :
    newDomainsCode s k = PostfixGuard.compile PostfixGuard.slots
      (Prefix.allGuards (fun i : Fin k => Prefix.domainGuard spec (.new (Prefix.workIndex i)))) := by
  unfold newDomainsCode
  rw [range_map_ofFn]
  have he : (fun i : Fin k => domainCode s (1+(s+k)+(s+i.val))) =
      (fun i : Fin k => PostfixGuard.compile PostfixGuard.slots
        (Prefix.domainGuard spec (.new (Prefix.workIndex i)))) := by
    funext i
    exact domainCode_spec spec (.new (Prefix.workIndex i))
  rw [he,code_all]

end RegisterAutomata.WireAutomaton
