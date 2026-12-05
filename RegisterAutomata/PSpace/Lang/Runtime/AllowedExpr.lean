import RegisterAutomata.PSpace.Lang.Runtime.StepSupported

namespace RegisterAutomata.PSpace.Lang.Runtime

/-- The operations (with their arities) that have finite microcode. -/
def AllowedOp : Op → Nat → Prop
  | .nil, 0 | .isNil, 1 | .tail, 1 | .head, 1 | .cons, 2
  | .succ, 1 | .pred, 1 | .isZero, 1 => True
  | _, _ => False

mutual

/-- A syntactic condition on source expressions: every operation is allowed. -/
def AllowedExpr {F : Type} : Expr F → Prop
  | .var _ => True
  | .lit _ => True
  | .op o args => AllowedOp o args.length ∧ AllowedExprs args
  | .ite c y n => AllowedExpr c ∧ AllowedExpr y ∧ AllowedExpr n
  | .letE v b => AllowedExpr v ∧ AllowedExpr b
  | .call _ args => AllowedExprs args
  | .fold c i b => AllowedExpr c ∧ AllowedExpr i ∧ AllowedExpr b

def AllowedExprs {F : Type} : List (Expr F) → Prop
  | [] => True
  | e :: es => AllowedExpr e ∧ AllowedExprs es

end

theorem allowedInstr_apply {F : Type} (o : Op) (k : Nat) (h : AllowedOp o k) :
    AllowedInstr (Instr.apply o k : Instr F) := by
  cases o <;> cases k with
  | zero => simp_all [AllowedOp, AllowedInstr]
  | succ k =>
      cases k with
      | zero => simp_all [AllowedOp, AllowedInstr]
      | succ k =>
          cases k with
          | zero => simp_all [AllowedOp, AllowedInstr]
          | succ k => simp_all [AllowedOp, AllowedInstr]

mutual

theorem allowed_compileExpr {F : Type} :
    ∀ e : Expr F, AllowedExpr e → ∀ i ∈ compileExpr e, AllowedInstr i
  | .var _, _, i, hi => by simp [compileExpr] at hi; subst hi; trivial
  | .lit _, _, i, hi => by simp [compileExpr] at hi; subst hi; trivial
  | .op o args, h, i, hi => by
      simp only [compileExpr, List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | hi
      · exact allowed_compileExprs args h.2 i hi
      · subst hi
        exact allowedInstr_apply o args.length h.1
  | .ite c y n, h, i, hi => by
      simp only [compileExpr, List.mem_append, List.mem_singleton] at hi
      rcases hi with (((hi | hi) | hi) | hi) | hi
      · exact allowed_compileExpr c h.1 i hi
      · subst hi; trivial
      · exact allowed_compileExpr y h.2.1 i hi
      · subst hi; trivial
      · exact allowed_compileExpr n h.2.2 i hi
  | .letE v b, h, i, hi => by
      simp only [compileExpr, List.mem_append, List.mem_singleton] at hi
      rcases hi with ((hi | hi) | hi) | hi
      · exact allowed_compileExpr v h.1 i hi
      · subst hi; trivial
      · exact allowed_compileExpr b h.2 i hi
      · subst hi; trivial
  | .call f args, h, i, hi => by
      simp only [compileExpr, List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | hi
      · exact allowed_compileExprs args h i hi
      · subst hi; trivial
  | .fold c ic b, h, i, hi => by
      simp only [compileExpr, List.mem_append, List.mem_singleton] at hi
      rcases hi with (((hi | hi) | hi) | hi) | hi
      · exact allowed_compileExpr c h.1 i hi
      · exact allowed_compileExpr ic h.2.1 i hi
      · subst hi; trivial
      · exact allowed_compileExpr b h.2.2 i hi
      · subst hi; trivial

theorem allowed_compileExprs {F : Type} :
    ∀ es : List (Expr F), AllowedExprs es → ∀ i ∈ compileExprs es, AllowedInstr i
  | [], _, i, hi => by simp [compileExprs] at hi
  | e :: es, h, i, hi => by
      simp only [compileExprs, List.mem_append] at hi
      rcases hi with hi | hi
      · exact allowed_compileExpr e h.1 i hi
      · exact allowed_compileExprs es h.2 i hi

end

/-- The checkable form of `AllowedProgram`. -/
theorem allowedProgram_of_bodies {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (h : ∀ f, AllowedExpr (P.body f)) : AllowedProgram P := by
  intro pc
  have hmem : fetch P pc ∈ functionCode P pc.1 := List.get_mem _ _
  simp only [functionCode, List.mem_append, List.mem_singleton] at hmem
  rcases hmem with hm | hm
  · exact allowed_compileExpr _ (h pc.1) _ hm
  · rw [hm]; trivial

end RegisterAutomata.PSpace.Lang.Runtime
