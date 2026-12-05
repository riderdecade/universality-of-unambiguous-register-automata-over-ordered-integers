import RegisterAutomata.Model.PostfixGuard

namespace RegisterAutomata.PostfixGuard

theorem lookup_primrec : Primrec₂ lookup :=
  Primrec.option_getD.comp Primrec.list_getElem? (Primrec.const 0)

theorem less_primrec : Primrec₂ less := by
  have hx := (Primrec.eq.comp (Primrec.fst (α := Nat) (β := Nat)) (Primrec.const 0)).not
  have hy := (Primrec.eq.comp (Primrec.snd (α := Nat) (β := Nat)) (Primrec.const 0)).not
  have hl := Primrec.nat_le.comp
    (Primrec.nat_add.comp (Primrec.fst (α := Nat) (β := Nat)) (Primrec.const 1)) Primrec.snd
  exact (hx.and (hy.and hl)).decide

theorem headBool_primrec : Primrec (fun s : List Bool => s.head?.getD false) :=
  Primrec.option_getD.comp Primrec.list_head? (Primrec.const false)

abbrev StepArgs := List Nat × (List Bool × Instruction)

/-- This is a uniform primitive-recursive evaluator step, not one program per guard. -/
theorem step_primrec : Primrec (fun p : StepArgs => step p.1 p.2.1 p.2.2) := by
  have he : Primrec (fun p : StepArgs => p.1) := Primrec.fst
  have hs : Primrec (fun p : StepArgs => p.2.1) := Primrec.fst.comp Primrec.snd
  have hop : Primrec (fun p : StepArgs => p.2.2) := Primrec.snd.comp Primrec.snd
  have htag : Primrec (fun p : StepArgs => p.2.2.1) := Primrec.fst.comp hop
  have hleft : Primrec (fun p : StepArgs => p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp hop)
  have hright : Primrec (fun p : StepArgs => p.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp hop)
  have hvleft := lookup_primrec.comp he hleft
  have hvright := lookup_primrec.comp he hright
  have hhead := headBool_primrec.comp hs
  have htail := Primrec.list_tail.comp hs
  have hsecond := headBool_primrec.comp htail
  have htailtail := Primrec.list_tail.comp htail
  have h0 := Primrec.list_cons.comp (Primrec.const true) hs
  have h1 := Primrec.list_cons.comp ((Primrec.eq.comp hvleft hvright).decide) hs
  have h2 := Primrec.list_cons.comp (less_primrec.comp hvleft hvright) hs
  have h3 := Primrec.list_cons.comp ((Primrec.dom_bool Bool.not).comp hhead) htail
  have h4 := Primrec.list_cons.comp ((Primrec.dom_bool₂ Bool.and).comp hsecond hhead) htailtail
  have hbad := Primrec.list_cons.comp (Primrec.const false) hs
  exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) h0
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) h1
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) h2
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) h3
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) h4 hbad))))

abbrev ProgramArgs := List Nat × List Instruction

theorem run_primrec : Primrec (fun p : ProgramArgs => run p.1 p.2 []) := by
  have hstep : Primrec₂ (fun (p : ProgramArgs) (s : List Bool × Instruction) =>
      step p.1 s.1 s.2) :=
    (step_primrec.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
  exact Primrec.list_foldl Primrec.snd (Primrec.const []) hstep

def execute (p : ProgramArgs) : Bool := (run p.1 p.2 []).head?.getD false

theorem execute_primrec : Primrec execute := headBool_primrec.comp run_primrec

theorem execute_computable : Computable execute := execute_primrec.to_comp

/-- The primitive-recursive wire evaluator returns the actual guard Boolean
    under the explicitly chosen bottom-incomparable rank semantics. -/
theorem execute_compile {k c : Nat} (constants : Fin c → Nat) (input : Nat)
    (old new : Fin k → Nat) (g : Guard k c) :
    execute (layout constants input old new, compile slots g) =
      check constants input old new g := by
  unfold execute
  rw [concrete_compile_correct]
  rfl

end RegisterAutomata.PostfixGuard
