import RegisterAutomata.Wire.WireTypedRun
import RegisterAutomata.Reduction.PrefixCompiler

namespace RegisterAutomata.WireAutomaton

abbrev Translation := Nat × Nat × List Nat

def translateSlot (p : Translation) (i : Nat) : Nat :=
  if i = 0 then 0
  else if i ≤ p.2.1 then p.1+i
  else if i ≤ 2*p.2.1 then 2*p.1+i
  else 1+(p.2.2[i-(1+2*p.2.1)]?).getD 0

def translateInstruction (p : Translation) (op : PostfixGuard.Instruction) :
    PostfixGuard.Instruction :=
  if op.1 = 1 ∨ op.1 = 2 then
    (op.1,translateSlot p op.2.1,translateSlot p op.2.2)
  else op

def translateProgram (p : Translation) (program : Program) : Program :=
  program.map (translateInstruction p)

theorem translateSlot_primrec : Primrec₂ translateSlot := by
  have hs : Primrec (fun p : Translation × Nat => p.1.1) := Primrec.fst.comp Primrec.fst
  have hk : Primrec (fun p : Translation × Nat => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hv : Primrec (fun p : Translation × Nat => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hi : Primrec (fun p : Translation × Nat => p.2) := Primrec.snd
  have htwok := Primrec.nat_mul.comp (Primrec.const 2) hk
  have hidx := Primrec.nat_sub.comp hi (Primrec.nat_add.comp (Primrec.const 1) htwok)
  have hconstant := Primrec.nat_add.comp (Primrec.const 1)
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp hv hidx) (Primrec.const 0))
  exact Primrec.ite (Primrec.eq.comp hi (Primrec.const 0)) (Primrec.const 0)
    (Primrec.ite (Primrec.nat_le.comp hi hk) (Primrec.nat_add.comp hs hi)
      (Primrec.ite (Primrec.nat_le.comp hi htwok)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hs) hi) hconstant))

theorem translateInstruction_primrec : Primrec₂ translateInstruction := by
  have hp : Primrec (fun p : Translation × PostfixGuard.Instruction => p.1) := Primrec.fst
  have ht : Primrec (fun p : Translation × PostfixGuard.Instruction => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hl : Primrec (fun p : Translation × PostfixGuard.Instruction => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hr : Primrec (fun p : Translation × PostfixGuard.Instruction => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.ite
    ((Primrec.eq.comp ht (Primrec.const 1)).or (Primrec.eq.comp ht (Primrec.const 2)))
    (ht.pair ((translateSlot_primrec.comp hp hl).pair (translateSlot_primrec.comp hp hr)))
    Primrec.snd

theorem translateProgram_primrec : Primrec₂ translateProgram :=
  Primrec.list_map Primrec.snd
    (translateInstruction_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

def translationOfSpec {s k c : Nat} (spec : Prefix.CoreSpec s c) : Translation :=
  (s,k,List.ofFn fun i => (spec.constantAnchor i).val)

theorem translateSlot_spec {s k c : Nat} (spec : Prefix.CoreSpec s c) (t : Term k c) :
    translateSlot (translationOfSpec (k := k) spec) (PostfixGuard.slots t) =
      PostfixGuard.slots (Prefix.translateTerm spec t) := by
  cases t with
  | input => rfl
  | old i =>
    have h1 : 1+i.val ≤ k := by omega
    simp [translateSlot,translationOfSpec,PostfixGuard.slots,Prefix.translateTerm,
      Prefix.workIndex,h1]
    omega
  | new i =>
    have h1 : ¬1+k+i.val ≤ k := by omega
    have h2 : 1+k+i.val ≤ 2*k := by omega
    simp [translateSlot,translationOfSpec,PostfixGuard.slots,Prefix.translateTerm,
      Prefix.workIndex,h1,h2]
    omega
  | constant i =>
    have h1 : ¬1+k+k+i.val ≤ k := by omega
    have h2 : ¬1+k+k+i.val ≤ 2*k := by omega
    have hidx : 1+k+k+i.val-(1+2*k) = i.val := by omega
    simp [translateSlot,translationOfSpec,PostfixGuard.slots,Prefix.translateTerm,
      Prefix.anchorIndex,h1,h2,hidx]

theorem translateProgram_spec {s k c : Nat} (spec : Prefix.CoreSpec s c) (g : Guard k c) :
    translateProgram (translationOfSpec (k := k) spec)
      (PostfixGuard.compile PostfixGuard.slots g) =
        PostfixGuard.compile PostfixGuard.slots (Prefix.translateGuard spec g) := by
  induction g with
  | truth => rfl
  | equal x y => simp [translateProgram,translateInstruction,PostfixGuard.compile,
      Prefix.translateGuard,translateSlot_spec]
  | less x y => simp [translateProgram,translateInstruction,PostfixGuard.compile,
      Prefix.translateGuard,translateSlot_spec]
  | neg g ih =>
    simpa [translateProgram,translateInstruction,PostfixGuard.compile,
      Prefix.translateGuard] using congrArg (fun p => p ++ [(3,0,0)]) ih
  | conj g h ihg ihh =>
    simp only [Prefix.translateGuard,PostfixGuard.compile,translateProgram,List.map_append]
    rw [← translateProgram,ihg,← translateProgram,ihh]
    rfl

end RegisterAutomata.WireAutomaton
