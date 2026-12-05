import RegisterAutomata.Statement.Encoding
import RegisterAutomata.Wire.WirePrefixCode
import RegisterAutomata.Wire.WireWord

namespace RegisterAutomata.WireAutomaton

abbrev WireSpec := Nat × Nat × List Nat
abbrev CompileArgs := WireSpec × Nat × Machine
abbrev EntryArgs := CompileArgs × Nat × Nat × Nat

def specWire {s c : Nat} (spec : Prefix.CoreSpec s c) : WireSpec :=
  (s,spec.zeroAnchor.val,List.ofFn fun i => (spec.constantAnchor i).val)

def compileInput {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) : CompileArgs := (specWire spec,a,encodeSource A)

def simulationCode (p : Translation × Program) : Program :=
  andCode (freezeCode p.1.1 p.1.2.1)
    (andCode (domainCode p.1.1 0)
      (andCode (newDomainsCode p.1.1 p.1.2.1) (translateProgram p.1 p.2)))

theorem simulationCode_primrec : Primrec simulationCode := by
  have hp : Primrec (fun p : Translation × Program => p.1) := Primrec.fst
  have hs := Primrec.fst.comp hp
  have hk := Primrec.fst.comp (Primrec.snd.comp hp)
  exact andCode_primrec.comp (freezeCode_primrec.comp hs hk)
    (andCode_primrec.comp (domainCode_primrec.comp hs (Primrec.const 0))
      (andCode_primrec.comp (newDomainsCode_primrec.comp hs hk)
        (translateProgram_primrec.comp hp Primrec.snd)))

def guardEntry (v : EntryArgs) : Program :=
  let p := v.1
  let s := p.1.1
  let k := p.2.2.1.2.1
  let a := p.2.1
  let q0 := p.2.2.1.2.2
  let source := v.2.1
  let x := v.2.2.1
  let target := v.2.2.2
  if source < s then
    if x = a ∧ target = (if source+1 < s then source+1 else s+q0) then
      prefixCode ((s,k),p.1.2.1,source)
    else falseCode
  else if x < a then
    if s ≤ target then
      simulationCode ((s,k,p.1.2.2),getGuard p.2.2.2.2 (source-s) x (target-s))
    else falseCode
  else falseCode

theorem guardEntry_primrec : Primrec guardEntry := by
  have hp : Primrec (fun v : EntryArgs => v.1) := Primrec.fst
  have hspec := Primrec.fst.comp hp
  have hs := Primrec.fst.comp hspec
  have hz := Primrec.fst.comp (Primrec.snd.comp hspec)
  have hc := Primrec.snd.comp (Primrec.snd.comp hspec)
  have ha := Primrec.fst.comp (Primrec.snd.comp hp)
  have hm := Primrec.snd.comp (Primrec.snd.comp hp)
  have hdim := Primrec.fst.comp hm
  have hk := Primrec.fst.comp (Primrec.snd.comp hdim)
  have hq0 := Primrec.snd.comp (Primrec.snd.comp hdim)
  have htable := Primrec.snd.comp (Primrec.snd.comp hm)
  have hsource : Primrec (fun v : EntryArgs => v.2.1) := Primrec.fst.comp Primrec.snd
  have hx : Primrec (fun v : EntryArgs => v.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have htarget : Primrec (fun v : EntryArgs => v.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hnext := Primrec.nat_add.comp hsource (Primrec.const 1)
  have hpTarget := Primrec.ite (Primrec.nat_lt.comp hnext hs) hnext (Primrec.nat_add.comp hs hq0)
  have hprefix := prefixCode_primrec.comp ((hs.pair hk).pair (hz.pair hsource))
  have hguard := getGuard_primrec.comp
    (htable.pair ((Primrec.nat_sub.comp hsource hs).pair
      (hx.pair (Primrec.nat_sub.comp htarget hs))))
  have hsim := simulationCode_primrec.comp ((hs.pair (hk.pair hc)).pair hguard)
  exact Primrec.ite (Primrec.nat_lt.comp hsource hs)
    (Primrec.ite ((Primrec.eq.comp hx ha).and (Primrec.eq.comp htarget hpTarget))
      hprefix (Primrec.const falseCode))
    (Primrec.ite (Primrec.nat_lt.comp hx ha)
      (Primrec.ite (Primrec.nat_le.comp hs htarget) hsim (Primrec.const falseCode))
      (Primrec.const falseCode))

theorem simulationCode_spec {s k c : Nat} (spec : Prefix.CoreSpec s c) (g : Guard k c) :
    simulationCode (translationOfSpec (k := k) spec,PostfixGuard.compile PostfixGuard.slots g) =
      PostfixGuard.compile PostfixGuard.slots
        (.conj Prefix.freezeAnchors
          (.conj (Prefix.domainGuard spec .input)
            (.conj (Prefix.allGuards (fun i : Fin k => Prefix.domainGuard spec (.new (Prefix.workIndex i))))
              (Prefix.translateGuard spec g)))) := by
  unfold simulationCode
  change andCode (freezeCode s k)
    (andCode (domainCode s 0) (andCode (newDomainsCode s k)
      (translateProgram (translationOfSpec (k := k) spec) (PostfixGuard.compile PostfixGuard.slots g)))) = _
  have hd := domainCode_spec spec (.input : Term (s+k) 0)
  change domainCode s 0 = _ at hd
  rw [freezeCode_spec,hd,newDomainsCode_spec spec,translateProgram_spec]
  rfl

theorem guardEntry_spec {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (p t : Fin (s+q)) (x : Fin (a+1)) :
    guardEntry (compileInput spec A,p.val,x.val,t.val) =
      PostfixGuard.compile PostfixGuard.slots ((Prefix.compile spec A).guard p x t) := by
  have htarget (j : Fin s) : (Prefix.prefixTarget spec A j).val =
      if j.val+1 < s then j.val+1 else s+A.initial.val := by
    unfold Prefix.prefixTarget
    split <;> rfl
  simp only [guardEntry,compileInput,specWire,encodeSource,Prefix.compile]
  by_cases hp : p.val < s
  · simp only [hp,if_pos,dif_pos,Fin.ext_iff,htarget]
    split <;> split <;> first | exact prefixCode_spec spec ⟨p.val,hp⟩ | rfl
  · simp only [hp]
    by_cases hx : x.val < a
    · simp only [hx,if_pos,dif_pos]
      by_cases ht : s ≤ t.val
      · simp only [ht,if_pos,dif_pos]
        have he := getGuard_encodeTable A
          (⟨p.val-s,by omega⟩ : Fin q) (⟨t.val-s,by omega⟩ : Fin q)
          (⟨x.val,hx⟩ : Fin a)
        rw [he]
        exact simulationCode_spec spec _
      · simp only [ht]
        rfl
    · simp only [hx]
      rfl

end RegisterAutomata.WireAutomaton
