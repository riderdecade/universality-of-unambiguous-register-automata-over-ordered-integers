import RegisterAutomata.PSpace.Lang.Runtime.ValueEncoding

namespace RegisterAutomata.PSpace.Lang.Runtime

inductive Instr (F : Type)
  | pushLit (value : V)
  | load (index : ℕ)
  | apply (op : Op) (arity : ℕ)
  | branch (falseOffset : ℕ)
  | jump (offset : ℕ)
  | enterLet
  | exitLet
  | call (fn : F) (arity : ℕ)
  | foldInit (exitOffset : ℕ)
  | foldNext (backOffset : ℕ)
  | ret
  deriving Repr

mutual

def compileExpr {F : Type} : Expr F → List (Instr F)
  | .var i => [.load i]
  | .lit v => [.pushLit v]
  | .op op args => compileExprs args ++ [.apply op args.length]
  | .ite c yes no =>
      let cc := compileExpr c
      let yc := compileExpr yes
      let nc := compileExpr no
      cc ++ [.branch (yc.length + 2)] ++ yc ++ [.jump (nc.length + 1)] ++ nc
  | .letE value body =>
      compileExpr value ++ [.enterLet] ++ compileExpr body ++ [.exitLet]
  | .call f args => compileExprs args ++ [.call f args.length]
  | .fold count init body =>
      let cc := compileExpr count
      let ic := compileExpr init
      let bc := compileExpr body
      cc ++ ic ++ [.foldInit (bc.length + 2)] ++ bc ++ [.foldNext bc.length]

def compileExprs {F : Type} : List (Expr F) → List (Instr F)
  | [] => []
  | e :: es => compileExpr e ++ compileExprs es

end

def functionCode {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (f : F) : List (Instr F) :=
  compileExpr (P.body f) ++ [.ret]

abbrev PC {F : Type} [Fintype F] [DecidableEq F] (P : Program F) :=
  Σ f : F, Fin (functionCode P f).length

instance {F : Type} [Fintype F] [DecidableEq F] (P : Program F) : Fintype (PC P) :=
  inferInstance

instance {F : Type} [Fintype F] [DecidableEq F] (P : Program F) : DecidableEq (PC P) :=
  inferInstance

@[simp] theorem compileExprs_nil {F : Type} :
    compileExprs ([] : List (Expr F)) = [] := rfl

@[simp] theorem compileExprs_cons {F : Type} (e : Expr F) (es : List (Expr F)) :
    compileExprs (e :: es) = compileExpr e ++ compileExprs es := rfl

theorem compileExprs_append {F : Type} (xs ys : List (Expr F)) :
    compileExprs (xs ++ ys) = compileExprs xs ++ compileExprs ys := by
  induction xs with
  | nil => rfl
  | cons e es ih => simp [compileExprs, ih, List.append_assoc]

theorem compileExprs_length {F : Type} (es : List (Expr F)) :
    (compileExprs es).length =
      (es.map fun e => (compileExpr e).length).sum := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [compileExprs, ih]

theorem compileExpr_length_pos {F : Type} (e : Expr F) :
    0 < (compileExpr e).length := by
  cases e <;> simp [compileExpr]

theorem functionCode_length_pos {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (f : F) : 0 < (functionCode P f).length := by
  simp [functionCode]

def entryPC {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (f : F) : PC P :=
  ⟨f, ⟨0, functionCode_length_pos P f⟩⟩

def fetch {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) : Instr F :=
  (functionCode P pc.1).get pc.2

end RegisterAutomata.PSpace.Lang.Runtime
