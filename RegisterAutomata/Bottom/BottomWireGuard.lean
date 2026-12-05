import RegisterAutomata.Bottom.BottomWireCodec

namespace RegisterAutomata.BottomWire
open WireAutomaton

abbrev Environment := Nat × List Bool × List Bool

def flag (p : Environment) (i : Nat) : Bool :=
  if i=0 then false else if i≤p.1 then p.2.1[i-1]?.getD false
  else if i≤2*p.1 then p.2.2[i-(1+p.1)]?.getD false else false

def instruction (p : Environment) (op : PostfixGuard.Instruction) : Program :=
  if op.1=1 then
    if flag p op.2.1 then (if flag p op.2.2 then truthCode else falseCode)
    else if flag p op.2.2 then falseCode else [op]
  else if op.1=2 then
    if flag p op.2.1 then falseCode else if flag p op.2.2 then falseCode else [op]
  else [op]

def translate (p : Environment) (g : Program) : Program := g.flatMap (instruction p)

theorem flag_primrec : Primrec₂ flag := by
  have hk : Primrec (fun p : Environment × Nat => p.1.1) := Primrec.fst.comp Primrec.fst
  have ho : Primrec (fun p : Environment × Nat => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hn : Primrec (fun p : Environment × Nat => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hOld := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp ho (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))) (Primrec.const false)
  have hNew := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp hn (Primrec.nat_sub.comp Primrec.snd (Primrec.nat_add.comp (Primrec.const 1) hk))) (Primrec.const false)
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const false)
    (Primrec.ite (Primrec.nat_le.comp Primrec.snd hk) hOld
      (Primrec.ite (Primrec.nat_le.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2) hk)) hNew (Primrec.const false)))

theorem instruction_primrec : Primrec₂ instruction := by
  have ht : Primrec (fun p : Environment × PostfixGuard.Instruction => p.2.1) := Primrec.fst.comp Primrec.snd
  have hx : Primrec (fun p : Environment × PostfixGuard.Instruction => flag p.1 p.2.2.1) := flag_primrec.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hy : Primrec (fun p : Environment × PostfixGuard.Instruction => flag p.1 p.2.2.2) := flag_primrec.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hraw : Primrec (fun p : Environment × PostfixGuard.Instruction => [p.2]) :=
    Primrec.list_cons.comp Primrec.snd (Primrec.const [])
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 1))
    (Primrec.ite (Primrec.eq.comp hx (Primrec.const true))
      (Primrec.ite (Primrec.eq.comp hy (Primrec.const true)) (Primrec.const truthCode) (Primrec.const falseCode))
      (Primrec.ite (Primrec.eq.comp hy (Primrec.const true)) (Primrec.const falseCode) hraw))
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 2))
      (Primrec.ite (Primrec.eq.comp hx (Primrec.const true)) (Primrec.const falseCode)
        (Primrec.ite (Primrec.eq.comp hy (Primrec.const true)) (Primrec.const falseCode) hraw)) hraw)

theorem translate_primrec : Primrec₂ translate :=
  Primrec.list_flatMap Primrec.snd (instruction_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

def environmentOf {k : Nat} (m n : BottomInteger.Mask k) : Environment := (k,List.ofFn m,List.ofFn n)

theorem flag_spec {k c : Nat} (m n : BottomInteger.Mask k) (t : Term k c) :
    flag (environmentOf m n) (PostfixGuard.slots t) = BottomInteger.bottomFlag m n t := by
  cases t with
  | input => rfl
  | old i =>
      have h : 1+i.val≤k := by omega
      simp [flag,environmentOf,PostfixGuard.slots,BottomInteger.bottomFlag,h]
  | new i =>
      have h1 : ¬1+k+i.val≤k := by omega
      have h2 : 1+k+i.val≤2*k := by omega
      have h3 : 1+k+i.val-(1+k)=i.val := by omega
      simp [flag,environmentOf,PostfixGuard.slots,BottomInteger.bottomFlag,h1,h2,h3]
  | constant i =>
      have h1 : ¬1+k+k+i.val≤k := by omega
      have h2 : ¬1+k+k+i.val≤2*k := by omega
      simp [flag,environmentOf,PostfixGuard.slots,BottomInteger.bottomFlag,h1,h2]

theorem translate_spec {k c : Nat} (m n : BottomInteger.Mask k) (g : Guard k c) :
    translate (environmentOf m n) (PostfixGuard.compile PostfixGuard.slots g) =
      PostfixGuard.compile PostfixGuard.slots (BottomInteger.translateGuard m n g) := by
  induction g with
  | truth => rfl
  | equal s t =>
      simp only [translate,PostfixGuard.compile,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        instruction,ite_true,flag_spec]
      cases hs : BottomInteger.bottomFlag m n s <;> cases ht : BottomInteger.bottomFlag m n t <;>
        simp [BottomInteger.translateGuard,hs,ht,PostfixGuard.compile,falseCode,truthCode,negCode]
  | less s t =>
      simp only [translate,PostfixGuard.compile,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        instruction,show ¬(2 : Nat)=1 by decide,ite_false,ite_true,flag_spec]
      cases hs : BottomInteger.bottomFlag m n s <;> cases ht : BottomInteger.bottomFlag m n t <;>
        simp [BottomInteger.translateGuard,hs,ht,PostfixGuard.compile,falseCode,truthCode,negCode]
  | neg g ih =>
      simp only [translate,PostfixGuard.compile,List.flatMap_append]
      rw [← translate,ih]
      rfl
  | conj g h ihg ihh =>
      simp only [translate,PostfixGuard.compile,List.flatMap_append]
      rw [← translate,ihg,← translate,ihh]
      rfl

theorem append_guard_code {k c : Nat} (g : Guard k c) :
    PostfixGuard.compile PostfixGuard.slots (AppendConstant.guard g) =
      PostfixGuard.compile PostfixGuard.slots g := by
  have ht (t : Term k c) : PostfixGuard.slots (AppendConstant.term t) = PostfixGuard.slots t := by
    cases t <;> rfl
  induction g <;> simp_all [AppendConstant.guard,PostfixGuard.compile]

abbrev CanonicalArgs := (Nat × Nat) × List Bool × Bool
def canonicalCode (p : CanonicalArgs) : Program :=
  allCodes ((List.range p.1.1).map fun i =>
    if p.2.1[i]?.getD false then
      eqCode (if p.2.2 then 1+p.1.1+i else 1+i) (1+p.1.1+p.1.1+p.1.2)
    else truthCode)

theorem canonicalCode_primrec : Primrec canonicalCode := by
  have hk : Primrec (fun p : CanonicalArgs => p.1.1) := Primrec.fst.comp Primrec.fst
  have hz : Primrec (fun p : CanonicalArgs => p.1.2) := Primrec.snd.comp Primrec.fst
  have hslot := Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1) hk) hk) hz
  have hb : Primrec (fun p : CanonicalArgs × Nat => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hf : Primrec (fun p : CanonicalArgs × Nat => p.1.2.1[p.2]?.getD false) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd) (Primrec.const false)
  have hc := eqCode_primrec.comp
    (Primrec.ite (Primrec.eq.comp hb (Primrec.const true))
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1) (hk.comp Primrec.fst)) Primrec.snd)
      (Primrec.nat_add.comp (Primrec.const 1) Primrec.snd)) (hslot.comp Primrec.fst)
  exact allCodes_primrec.comp (Primrec.list_map (Primrec.list_range.comp hk)
    (Primrec.ite (Primrec.eq.comp hf (Primrec.const true)) hc (Primrec.const truthCode)))

theorem conjunction_code {k c : Nat} (gs : List (Guard k c)) :
    allCodes (gs.map (PostfixGuard.compile PostfixGuard.slots)) =
      PostfixGuard.compile PostfixGuard.slots (BottomInteger.conjunction gs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      change andCode (PostfixGuard.compile PostfixGuard.slots g)
        (allCodes (gs.map (PostfixGuard.compile PostfixGuard.slots))) = _
      rw [ih]
      rfl

theorem canonicalCode_spec {k c : Nat} (m : BottomInteger.Mask k) (b : Bool) (zero : Fin c) :
    canonicalCode ((k,zero.val),List.ofFn m,b) =
      PostfixGuard.compile PostfixGuard.slots (BottomInteger.canonicalGuard b m zero) := by
  unfold canonicalCode BottomInteger.canonicalGuard
  rw [range_map_ofFn,← conjunction_code,List.map_ofFn]
  apply congrArg allCodes
  apply congrArg List.ofFn
  funext i
  simp only [List.getElem?_ofFn,i.isLt,dif_pos,Option.getD_some]
  cases hm : m i <;> cases b <;>
    simp [hm,PostfixGuard.compile,PostfixGuard.slots,eqCode,truthCode]

end RegisterAutomata.BottomWire
