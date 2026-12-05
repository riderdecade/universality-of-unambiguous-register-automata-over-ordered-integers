import RegisterAutomata.PSpace.Lang.Rules

namespace RegisterAutomata.PSpace.Lang

/-!
Executable-source contract for the repaired AL layer.

Unlike the original `Eval` wrapper, these mutually inductive judgments inspect
`Expr`, `Program.body`, calls, and folds.  Time counts source evaluation nodes;
space is a checked upper bound on all live environments, arguments, results,
and fold frames.  The runtime compiler will simulate these derivations.
-/

def valuesSize (xs : List V) : ℕ := (xs.map V.size).sum

def frameSize (env : List V) : ℕ := env.length + valuesSize env

def savedFrameSize (env : List V) : ℕ := frameSize env + 1

def foldFrameSize (env : List V) (index remaining : ℕ) : ℕ :=
  savedFrameSize env + V.size (.nat index) + V.size (.nat remaining)

mutual

inductive SourceEval {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : List V → Expr F → V → ℕ → ℕ → Prop
  | var {env i v} (hget : env[i]? = some v) :
      SourceEval P env (.var i) v 1 (max (frameSize env) (V.size v))
  | lit {env v} :
      SourceEval P env (.lit v) v 1 (max (frameSize env) (V.size v))
  | op {env o args values v t sp}
      (hargs : SourceEvalList P env args values t sp)
      (hop : evalOp o values = some v) :
      SourceEval P env (.op o args) v (t + 1)
        (max sp (frameSize env + valuesSize values + V.size v))
  | iteTrue {env c yes no v tc sc t sp}
      (hc : SourceEval P env c (.nat 1) tc sc)
      (hy : SourceEval P env yes v t sp) :
      SourceEval P env (.ite c yes no) v (tc + t + 1)
        (max sc (max sp (max (frameSize env) (V.size v))))
  | iteFalse {env c yes no v tc sc t sp}
      (hc : SourceEval P env c (.nat 0) tc sc)
      (hn : SourceEval P env no v t sp) :
      SourceEval P env (.ite c yes no) v (tc + t + 1)
        (max sc (max sp (max (frameSize env) (V.size v))))
  | letE {env value body a v ta sa t sp}
      (ha : SourceEval P env value a ta sa)
      (hb : SourceEval P (a :: env) body v t sp) :
      SourceEval P env (.letE value body) v (ta + t + 1)
        (max sa (max (sp + savedFrameSize env)
          (max (frameSize (a :: env) + savedFrameSize env)
            (max (frameSize env) (V.size v)))))
  | call {env f args values v ta sa t sp}
      (hargs : SourceEvalList P env args values ta sa)
      (harity : values.length = P.arity f)
      (hbody : SourceEval P values (P.body f) v t sp) :
      SourceEval P env (.call f args) v (ta + t + 1)
        (max sa (max (sp + savedFrameSize env)
          (max (frameSize values + savedFrameSize env)
            (max (frameSize env) (V.size v)))))
  | fold {env count init body n acc v tc sc ti si t sp}
      (hcount : SourceEval P env count (.nat n) tc sc)
      (hinit : SourceEval P env init acc ti si)
      (hfold : SourceFold P env body 0 n acc v t sp) :
      SourceEval P env (.fold count init body) v (tc + ti + t + 1)
        (max sc (max (si + V.size (.nat n))
          (max sp (max (frameSize env) (V.size v)))))

inductive SourceEvalList {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : List V → List (Expr F) → List V → ℕ → ℕ → Prop
  | nil {env} : SourceEvalList P env [] [] 0 (frameSize env)
  | cons {env e es v vs te se ts ss}
      (head : SourceEval P env e v te se)
      (tail : SourceEvalList P env es vs ts ss) :
      SourceEvalList P env (e :: es) (v :: vs) (te + ts)
        (max se (max (ss + V.size v)
          (frameSize env + V.size v + valuesSize vs)))

inductive SourceFold {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : List V → Expr F →
    ℕ → ℕ → V → V → ℕ → ℕ → Prop
  | zero {env body i acc} :
      SourceFold P env body i 0 acc acc 0
        (frameSize env + V.size acc + i.size)
  | succ {env body i n acc next out t₁ sp₁ t₂ sp₂}
      (step : SourceEval P ([.nat i, acc] ++ env) body next t₁ sp₁)
      (rest : SourceFold P env body (i + 1) n next out t₂ sp₂) :
      SourceFold P env body i (n + 1) acc out (t₁ + t₂ + 1)
        (max (frameSize env + V.size out)
          (max (sp₁ + foldFrameSize env i (n + 1))
            (max sp₂ (frameSize env + V.size acc + V.size next +
              V.size (.nat i) + V.size (.nat (n + 1))))))

end

theorem SourceEvalList.space_lower {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {es : List (Expr F)}
    {vs : List V} {t sp : ℕ} (h : SourceEvalList P env es vs t sp) :
    frameSize env + valuesSize vs ≤ sp := by
  cases h with
  | nil => simp [valuesSize]
  | cons =>
      simp only [valuesSize, List.map_cons, List.sum_cons]
      omega

theorem SourceFold.space_lower {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {body : Expr F} {i n : ℕ}
    {acc out : V} {t sp : ℕ} (h : SourceFold P env body i n acc out t sp) :
    frameSize env + V.size out ≤ sp := by
  cases h <;> omega

theorem SourceEval.space_lower {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {e : Expr F} {v : V} {t sp : ℕ}
    (h : SourceEval P env e v t sp) :
    frameSize env ≤ sp ∧ V.size v ≤ sp := by
  cases h <;> constructor <;> omega

theorem SourceEval.time_pos {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {e : Expr F} {v : V} {t sp : ℕ}
    (h : SourceEval P env e v t sp) : 0 < t := by
  cases h <;> omega

theorem SourceEvalList.length_eq {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {env : List V} {es : List (Expr F)}
    {vs : List V} {t sp : ℕ} (eval : SourceEvalList P env es vs t sp) :
    es.length = vs.length := by
  induction t using Nat.strong_induction_on generalizing es vs sp with
  | h t ih =>
      cases eval with
      | nil => rfl
      | cons head tail =>
          have hp := SourceEval.time_pos head
          have htail := ih _ (by omega) tail
          simp only [List.length_cons]
          exact congrArg Nat.succ htail

end RegisterAutomata.PSpace.Lang
