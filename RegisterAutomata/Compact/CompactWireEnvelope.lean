import RegisterAutomata.Compact.CompactWireTranslate

namespace RegisterAutomata.CompactWire
open WireAutomaton

def prefixCode (k : Nat) : Program :=
  allCodes ((List.range (k+1)).map fun i => eqCode (k+2+i) 0)
def oldCode (p : Environment) : Program :=
  allCodes ((List.range p.1.1).map fun i => canonicalCode (p.1.2,p.2.2.1[i]?.getD 0,2+i))
def newCode (p : Environment) : Program :=
  allCodes ((List.range p.1.1).map fun i => canonicalCode (p.1.2,p.2.2.2.1[i]?.getD 0,p.1.1+3+i))
def simulationCode (p : Environment) (g : Program) : Program :=
  andCode (eqCode (p.1.1+2) 1)
    (andCode (canonicalCode (p.1.2,p.2.1,0))
      (andCode (oldCode p) (andCode (newCode p) (translatedCode p g))))

theorem prefixCode_primrec : Primrec prefixCode := by
  have hf : Primrec₂ (fun k i : Nat => eqCode (k+2+i) 0) :=
    eqCode_primrec.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)) Primrec.snd) (Primrec.const 0)
  exact allCodes_primrec.comp (Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1))) hf)

theorem oldCode_primrec : Primrec oldCode := by
  have hk : Primrec (fun p : Environment => p.1.1) := Primrec.fst.comp Primrec.fst
  have hs : Primrec (fun p : Environment × Nat => p.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have ho : Primrec (fun p : Environment × Nat => p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hf : Primrec₂ (fun (p : Environment) (i : Nat) => canonicalCode (p.1.2,p.2.2.1[i]?.getD 0,2+i)) :=
    canonicalCode_primrec.comp (hs.pair
      ((Primrec.option_getD.comp (Primrec.list_getElem?.comp ho Primrec.snd) (Primrec.const 0)).pair
        (Primrec.nat_add.comp (Primrec.const 2) Primrec.snd)))
  exact allCodes_primrec.comp (Primrec.list_map (Primrec.list_range.comp hk) hf)

theorem newCode_primrec : Primrec newCode := by
  have hk : Primrec (fun p : Environment => p.1.1) := Primrec.fst.comp Primrec.fst
  have hs : Primrec (fun p : Environment × Nat => p.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hn : Primrec (fun p : Environment × Nat => p.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hf : Primrec₂ (fun (p : Environment) (i : Nat) => canonicalCode (p.1.2,p.2.2.2.1[i]?.getD 0,p.1.1+3+i)) :=
    canonicalCode_primrec.comp (hs.pair
      ((Primrec.option_getD.comp (Primrec.list_getElem?.comp hn Primrec.snd) (Primrec.const 0)).pair
        (Primrec.nat_add.comp (Primrec.nat_add.comp (hk.comp Primrec.fst) (Primrec.const 3)) Primrec.snd)))
  exact allCodes_primrec.comp (Primrec.list_map (Primrec.list_range.comp hk) hf)

theorem simulationCode_primrec : Primrec₂ simulationCode := by
  have hk : Primrec (fun p : Environment × Program => p.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hs : Primrec (fun p : Environment × Program => p.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hi : Primrec (fun p : Environment × Program => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  exact andCode_primrec.comp
    (eqCode_primrec.comp (Primrec.nat_add.comp hk (Primrec.const 2)) (Primrec.const 1))
    (andCode_primrec.comp (canonicalCode_primrec.comp (hs.pair (hi.pair (Primrec.const 0))))
      (andCode_primrec.comp (oldCode_primrec.comp Primrec.fst)
        (andCode_primrec.comp (newCode_primrec.comp Primrec.fst) translatedCode_primrec)))

theorem prefixCode_spec (k : Nat) : prefixCode k =
    PostfixGuard.compile PostfixGuard.slots (Compact.singlePrefixGuard k) := by
  unfold prefixCode
  rw [range_map_ofFn]
  have he : (fun i : Fin (k+1) => eqCode (k+2+i.val) 0) =
      (fun i : Fin (k+1) => PostfixGuard.compile PostfixGuard.slots (Guard.equal (.new i) (.input : Term (k+1) 0))) := by
    funext i
    simp only [eqCode,PostfixGuard.compile,PostfixGuard.slots]
    simp [Nat.add_comm,Nat.add_left_comm]
  rw [he]
  exact code_all _

theorem oldCode_spec {s k c : Nat} (ci : Fin c → Fin s) (it : Compact.Tag s)
    (ot nt : Fin k → Compact.Tag s) : oldCode (environmentOf ci it ot nt) =
      PostfixGuard.compile PostfixGuard.slots
        (Compact.allConditions (fun i => Compact.canonicalGuard (ot i) (.old i.succ))) := by
  unfold oldCode
  dsimp only [environmentOf]
  rw [range_map_ofFn]
  have he : (fun i : Fin k => canonicalCode
      (s,(List.ofFn fun j => (Compact.tagNumber (ot j)).val)[i.val]?.getD 0,2+i.val)) =
      (fun i : Fin k => PostfixGuard.compile PostfixGuard.slots
        (Compact.canonicalGuard (ot i) (.old i.succ))) := by
    funext i
    simp only [List.getElem?_ofFn,i.isLt,dif_pos,Option.getD_some]
    convert canonicalCode_spec (ot i) (Term.old i.succ) using 1
    simp [PostfixGuard.slots,Fin.val_succ,Nat.add_comm,Nat.add_left_comm]
  rw [he]
  exact code_all _

theorem newCode_spec {s k c : Nat} (ci : Fin c → Fin s) (it : Compact.Tag s)
    (ot nt : Fin k → Compact.Tag s) : newCode (environmentOf ci it ot nt) =
      PostfixGuard.compile PostfixGuard.slots
        (Compact.allConditions (fun i => Compact.canonicalGuard (nt i) (.new i.succ))) := by
  unfold newCode
  dsimp only [environmentOf]
  rw [range_map_ofFn]
  have he : (fun i : Fin k => canonicalCode
      (s,(List.ofFn fun j => (Compact.tagNumber (nt j)).val)[i.val]?.getD 0,k+3+i.val)) =
      (fun i : Fin k => PostfixGuard.compile PostfixGuard.slots
        (Compact.canonicalGuard (nt i) (.new i.succ))) := by
    funext i
    simp only [List.getElem?_ofFn,i.isLt,dif_pos,Option.getD_some]
    convert canonicalCode_spec (nt i) (Term.new i.succ) using 1
    simp [PostfixGuard.slots,Fin.val_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  rw [he]
  exact code_all _

theorem simulationCode_spec {s k c : Nat} (ci : Fin c → Fin s) (it : Compact.Tag s)
    (ot nt : Fin k → Compact.Tag s) (g : Guard k c) :
    simulationCode (environmentOf ci it ot nt) (PostfixGuard.compile PostfixGuard.slots g) =
      PostfixGuard.compile PostfixGuard.slots (Compact.simulationGuard ci it ot nt g) := by
  unfold simulationCode
  rw [oldCode_spec,newCode_spec,translatedCode_spec]
  have hi := canonicalCode_spec it (Term.input : Term (k+1) 0)
  change canonicalCode (s,(Compact.tagNumber it).val,0) = _ at hi
  dsimp only [environmentOf]
  rw [hi]
  simp only [Compact.simulationGuard,PostfixGuard.compile,PostfixGuard.slots,andCode,eqCode]
  simp [Nat.add_left_comm]

end RegisterAutomata.CompactWire
