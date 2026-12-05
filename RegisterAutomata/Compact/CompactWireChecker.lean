import RegisterAutomata.Compact.CompactWireInteger

namespace RegisterAutomata.CompactWire
open WireAutomaton

/-- Fixed-size checker query: no list of source-alphabet entries is constructed. -/
def checkerGuard (v : WireSpec × Nat × Nat × Nat) : Program :=
  if v.2.1 = 0 then
    if v.2.2.1 = 0 ∧ v.2.2.2 = 1 then prefixCode 0 else falseCode
  else if v.2.2.1 ≠ 0 ∧ v.2.2.2 = 1 then
    simulationCode ((0,v.1.1),letterTag v.1.1 v.2.2.1,[],[],v.1.2.2) truthCode
  else falseCode

theorem checkerGuard_primrec : Primrec checkerGuard := by
  have hs : Primrec (fun v : WireSpec × Nat × Nat × Nat => v.1.1) := Primrec.fst.comp Primrec.fst
  have hc : Primrec (fun v : WireSpec × Nat × Nat × Nat => v.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hp : Primrec (fun v : WireSpec × Nat × Nat × Nat => v.2.1) := Primrec.fst.comp Primrec.snd
  have hx : Primrec (fun v : WireSpec × Nat × Nat × Nat => v.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ht : Primrec (fun v : WireSpec × Nat × Nat × Nat => v.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have he : Primrec (fun v : WireSpec × Nat × Nat × Nat =>
      ((0,v.1.1),letterTag v.1.1 v.2.2.1,([] : List Nat),([] : List Nat),v.1.2.2)) :=
    ((Primrec.const 0).pair hs).pair
    ((letterTag_primrec.comp hs hx).pair ((Primrec.const []).pair ((Primrec.const []).pair hc)))
  exact Primrec.ite (Primrec.eq.comp hp (Primrec.const 0))
    (Primrec.ite ((Primrec.eq.comp hx (Primrec.const 0)).and (Primrec.eq.comp ht (Primrec.const 1)))
      (Primrec.const (prefixCode 0)) (Primrec.const falseCode))
    (Primrec.ite (((Primrec.eq.comp hx (Primrec.const 0)).not).and (Primrec.eq.comp ht (Primrec.const 1)))
      (simulationCode_primrec.comp he (Primrec.const truthCode)) (Primrec.const falseCode))

theorem checkerGuard_spec {a c s : Nat} (spec : Prefix.CoreSpec s c)
    (p t : Fin 2) (x : Fin (a*(s+2)+1)) :
    checkerGuard (specWire spec,p.val,x.val,t.val) =
      PostfixGuard.compile PostfixGuard.slots
        ((Compact.arithmeticCompile spec (Compact.trivialAutomaton a c)).guard p x t) := by
  have hg := arithmetic_guardEntry_spec spec (Compact.trivialAutomaton a c) p t x
  rw [← hg]
  fin_cases p <;> fin_cases t
  all_goals by_cases hx : x.val = 0
  all_goals simp only [checkerGuard,guardEntry,compileInput,specWire,encodeSource,
    Compact.trivialAutomaton,Fin.val_zero,stateControl,stateTags,zeroTags,
    Nat.pow_zero,Nat.div_one,List.range_zero,List.map_nil,entryEnvironment,
    Nat.sub_self,hx,ite_true,ite_false,ne_eq,not_true_eq_false,
    not_false_eq_true,and_false,and_true,one_ne_zero,zero_ne_one]
  have hb : letterSymbol s x.val < a := by
    unfold letterSymbol
    apply Nat.div_lt_of_lt_mul
    have hm : (s+2)*a = a*(s+2) := Nat.mul_comm _ _
    have hxlt := x.isLt
    omega
  have hh := getGuard_encodeTable (Compact.trivialAutomaton a c) (0 : Fin 1) (0 : Fin 1)
    ⟨letterSymbol s x.val,hb⟩
  change getGuard (encodeTable (Compact.trivialAutomaton a c)) 0 (letterSymbol s x.val) 0 = truthCode at hh
  unfold Compact.trivialAutomaton at hh
  rw [hh]

end RegisterAutomata.CompactWire
