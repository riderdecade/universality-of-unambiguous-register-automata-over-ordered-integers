import RegisterAutomata.PSpace.Lang.Runtime.Prologue

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

inductive BitsEpilogueLabel
  | decode
  | reverse
  | clear
  deriving Fintype, DecidableEq

structure BitsEpilogueVar where
  head : Option VTok
  bit : Bool
  ok : Bool
  deriving Fintype, DecidableEq, Inhabited

private def bitsEpilogueInit : BitsEpilogueVar := ⟨none, false, true⟩

private def BitsEpilogueVar.isListOpen (v : BitsEpilogueVar) : Bool :=
  decide (v.head = some .listOpen)

private def BitsEpilogueVar.isClose (v : BitsEpilogueVar) : Bool :=
  decide (v.head = some .close)

private def expectTok (expected : VTok) (v : BitsEpilogueVar)
    (actual : Option VTok) : BitsEpilogueVar :=
  { v with ok := v.ok && decide (actual = some expected) }

private def readBit (v : BitsEpilogueVar) (actual : Option VTok) : BitsEpilogueVar :=
  match actual with
  | some (.bit b) => { v with bit := b }
  | _ => { v with ok := false }

private def consumeBitBlock (onSuccess : TM2.Stmt dataLayout.Γ BitsEpilogueLabel BitsEpilogueVar) :
    TM2.Stmt dataLayout.Γ BitsEpilogueLabel BitsEpilogueVar :=
  TM2.Stmt.pop DataKey.values (expectTok .natOpen)
    (TM2.Stmt.pop DataKey.values (expectTok (.bit true))
      (TM2.Stmt.pop DataKey.values (expectTok (.bit false))
        (TM2.Stmt.pop DataKey.values readBit
          (TM2.Stmt.pop DataKey.values (expectTok .close)
            (TM2.Stmt.branch (fun v => v.ok) onSuccess TM2.Stmt.halt)))))

def bitsEpilogue : Prog dataLayout where
  Label := BitsEpilogueLabel
  Var := BitsEpilogueVar
  main := .decode
  initial := bitsEpilogueInit
  code
    | .decode =>
        TM2.Stmt.peek DataKey.values (fun _ a => ⟨a, false, true⟩)
          (TM2.Stmt.branch (fun v => v.head.isSome)
            (TM2.Stmt.branch BitsEpilogueVar.isListOpen
              (TM2.Stmt.pop DataKey.values (expectTok .listOpen)
                (TM2.Stmt.branch (fun v => v.ok)
                  (TM2.Stmt.load (fun _ => bitsEpilogueInit)
                    (TM2.Stmt.goto fun _ => .decode))
                  TM2.Stmt.halt))
              (TM2.Stmt.branch BitsEpilogueVar.isClose
                (TM2.Stmt.pop DataKey.values (expectTok .close)
                  (TM2.Stmt.load (fun _ => bitsEpilogueInit)
                    (TM2.Stmt.goto fun _ => .reverse)))
                (consumeBitBlock
                  (TM2.Stmt.push DataKey.input (fun v => v.bit)
                    (TM2.Stmt.load (fun _ => bitsEpilogueInit)
                      (TM2.Stmt.goto fun _ => .decode))))))
            TM2.Stmt.halt)
    | .reverse =>
        TM2.Stmt.peek DataKey.input
          (fun v a => { v with bit := a.getD false, ok := a.isSome })
          (TM2.Stmt.branch (fun v => v.ok)
            (TM2.Stmt.pop DataKey.input (fun v _ => v)
              (TM2.Stmt.push DataKey.output (fun v => v.bit)
                (TM2.Stmt.load (fun _ => bitsEpilogueInit)
                  (TM2.Stmt.goto fun _ => .reverse))))
            (TM2.Stmt.load (fun _ => bitsEpilogueInit)
              (TM2.Stmt.goto fun _ => .clear)))
    | .clear =>
        TM2.Stmt.peek DataKey.env (fun _ a => ⟨a, false, true⟩)
          (TM2.Stmt.branch (fun v => v.head.isSome)
            (TM2.Stmt.pop DataKey.env (fun v _ => v)
              (TM2.Stmt.load (fun _ => bitsEpilogueInit)
                (TM2.Stmt.goto fun _ => .clear)))
            (TM2.Stmt.load (fun _ => bitsEpilogueInit) TM2.Stmt.halt))

def bitsEpilogueStacks (input output : List Bool) (env values : List VTok) :
    Stacks dataLayout
  | .input => input
  | .output => output
  | .env => env
  | .values => values
  | .restore | .copy | .depth => []

abbrev BitsEpilogueCfg := (compile bitsEpilogue).Cfg

def bitsEpilogueCfg (l : Option BitsEpilogueLabel) (input output : List Bool)
    (env values : List VTok) : BitsEpilogueCfg where
  l := l
  var := bitsEpilogueInit
  stk := bitsEpilogueStacks input output env values

private theorem step_decode_open (input output : List Bool) (env tail : List VTok) :
    (compile bitsEpilogue).step
      (bitsEpilogueCfg (some .decode) input output env (.listOpen :: tail)) =
    some (bitsEpilogueCfg (some .decode) input output env tail) := by
  simp [bitsEpilogue, bitsEpilogueCfg, bitsEpilogueStacks, bitsEpilogueInit,
    BitsEpilogueVar.isListOpen, BitsEpilogueVar.isClose, expectTok,
    compile, dataLayout, DataKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext k
  cases k <;> rfl

private theorem step_decode_block (b : Bool) (input output : List Bool)
    (env tail : List VTok) :
    (compile bitsEpilogue).step
      (bitsEpilogueCfg (some .decode) input output env (bitBlock b ++ tail)) =
    some (bitsEpilogueCfg (some .decode) (b :: input) output env tail) := by
  cases b <;>
    simp [bitsEpilogue, consumeBitBlock, bitsEpilogueCfg, bitsEpilogueStacks,
      bitsEpilogueInit, BitsEpilogueVar.isListOpen, BitsEpilogueVar.isClose,
      expectTok, readBit, bitBlock, compile, dataLayout, DataKey.Alphabet,
      Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext k <;> cases k <;> rfl

private theorem step_decode_close (input output : List Bool) (env : List VTok) :
    (compile bitsEpilogue).step
      (bitsEpilogueCfg (some .decode) input output env [.close]) =
    some (bitsEpilogueCfg (some .reverse) input output env []) := by
  simp [bitsEpilogue, bitsEpilogueCfg, bitsEpilogueStacks, bitsEpilogueInit,
    BitsEpilogueVar.isListOpen, BitsEpilogueVar.isClose, expectTok,
    compile, dataLayout, DataKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext k
  cases k <;> rfl

private theorem step_reverse_cons (b : Bool) (input output : List Bool)
    (env : List VTok) :
    (compile bitsEpilogue).step
      (bitsEpilogueCfg (some .reverse) (b :: input) output env []) =
    some (bitsEpilogueCfg (some .reverse) input (b :: output) env []) := by
  simp [bitsEpilogue, bitsEpilogueCfg, bitsEpilogueStacks, bitsEpilogueInit,
    compile, dataLayout, DataKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext k
  cases k <;> rfl

private theorem step_reverse_nil (output : List Bool) (env : List VTok) :
    (compile bitsEpilogue).step
      (bitsEpilogueCfg (some .reverse) [] output env []) =
    some (bitsEpilogueCfg (some .clear) [] output env []) := by
  simp [bitsEpilogue, bitsEpilogueCfg, bitsEpilogueStacks, bitsEpilogueInit,
    compile, dataLayout, DataKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  rfl

private theorem step_clear_cons (t : VTok) (output : List Bool) (tail : List VTok) :
    (compile bitsEpilogue).step
      (bitsEpilogueCfg (some .clear) [] output (t :: tail) []) =
    some (bitsEpilogueCfg (some .clear) [] output tail []) := by
  simp [bitsEpilogue, bitsEpilogueCfg, bitsEpilogueStacks,
    bitsEpilogueInit, compile, dataLayout, DataKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext k
  cases k <;> rfl

private theorem step_clear_nil (output : List Bool) :
    (compile bitsEpilogue).step
      (bitsEpilogueCfg (some .clear) [] output [] []) =
    some (bitsEpilogueCfg none [] output [] []) := by
  simp [bitsEpilogue, bitsEpilogueCfg, bitsEpilogueStacks, bitsEpilogueInit,
    compile, dataLayout, DataKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  rfl

def bitsEpilogueRunFrom (c : BitsEpilogueCfg) (n : Nat) : Option BitsEpilogueCfg :=
  (fun o => o.bind (compile bitsEpilogue).step)^[n] (some c)

private theorem bitsEpilogueRunFrom_one {a b : BitsEpilogueCfg}
    (h : (compile bitsEpilogue).step a = some b) :
    bitsEpilogueRunFrom a 1 = some b := by
  simpa [bitsEpilogueRunFrom] using h

private theorem bitsEpilogueRunFrom_add {a b c : BitsEpilogueCfg} {n m : Nat}
    (h₁ : bitsEpilogueRunFrom a n = some b)
    (h₂ : bitsEpilogueRunFrom b m = some c) :
    bitsEpilogueRunFrom a (n + m) = some c := by
  rw [bitsEpilogueRunFrom, Nat.add_comm, Function.iterate_add_apply]
  rw [show (fun o => o.bind (compile bitsEpilogue).step)^[n] (some a) = some b by
    simpa [bitsEpilogueRunFrom] using h₁]
  simpa [bitsEpilogueRunFrom] using h₂

private theorem decode_blocks (ys : List Bool) (tail : List VTok)
    (input output : List Bool) (env : List VTok) :
    bitsEpilogueRunFrom
      (bitsEpilogueCfg (some .decode) input output env (ys.flatMap bitBlock ++ tail))
      ys.length =
    some (bitsEpilogueCfg (some .decode) (ys.reverse ++ input) output env tail) := by
  induction ys generalizing input with
  | nil => simp [bitsEpilogueRunFrom, bitsEpilogueCfg]
  | cons b ys ih =>
      simp only [List.flatMap_cons, List.length_cons]
      rw [show ys.length + 1 = 1 + ys.length by omega]
      apply bitsEpilogueRunFrom_add
      · exact bitsEpilogueRunFrom_one (step_decode_block b input output env _)
      · simpa [List.reverse_cons, List.append_assoc] using ih (b :: input)

private theorem reverse_bits (input output : List Bool) (env : List VTok) :
    bitsEpilogueRunFrom
      (bitsEpilogueCfg (some .reverse) input output env []) input.length =
    some (bitsEpilogueCfg (some .reverse) [] (input.reverse ++ output) env []) := by
  induction input generalizing output with
  | nil => simp [bitsEpilogueRunFrom, bitsEpilogueCfg]
  | cons b input ih =>
      rw [List.length_cons, show input.length + 1 = 1 + input.length by omega]
      apply bitsEpilogueRunFrom_add
      · exact bitsEpilogueRunFrom_one (step_reverse_cons b input output env)
      · simpa [List.reverse_cons, List.append_assoc] using ih (b :: output)

private theorem clear_tokens (env : List VTok) (output : List Bool) :
    bitsEpilogueRunFrom
      (bitsEpilogueCfg (some .clear) [] output env []) env.length =
    some (bitsEpilogueCfg (some .clear) [] output [] []) := by
  induction env with
  | nil => simp [bitsEpilogueRunFrom, bitsEpilogueCfg]
  | cons t env ih =>
      rw [List.length_cons, show env.length + 1 = 1 + env.length by omega]
      apply bitsEpilogueRunFrom_add
      · exact bitsEpilogueRunFrom_one (step_clear_cons t output env)
      · exact ih

private theorem bitsEpilogue_start_stacks (env : List V) (y : List Bool) :
    dataStacks [] [] env [bitsV y] [] [] 0 =
      bitsEpilogueStacks [] [] (encodeValues env) (encodeV (bitsV y)) := by
  funext k
  cases k <;> simp [dataStacks, bitsEpilogueStacks, encodeValues] <;> rfl

private theorem bitsEpilogue_final_stacks (y : List Bool) :
    finalStacks dataLayout (Equiv.refl Bool) y = bitsEpilogueStacks [] y [] [] := by
  funext k
  cases k with
  | input | env | values | restore | copy | depth =>
      simp [finalStacks, dataLayout, bitsEpilogueStacks]
  | output =>
      simp only [finalStacks, dataLayout, bitsEpilogueStacks, dite_true]
      change List.map (fun b : Bool => b) y = y
      exact List.map_id y

theorem bitsEpilogue_run_general (env : List V) (y : List Bool) :
    machineRun bitsEpilogue
      (dataStacks [] [] env [bitsV y] [] [] 0)
      (2 * y.length + (encodeValues env).length + 4) =
    some (haltCfg bitsEpilogue (finalStacks dataLayout (Equiv.refl Bool) y)) := by
  rw [bitsEpilogue_start_stacks, bitsEpilogue_final_stacks]
  change bitsEpilogueRunFrom
    (bitsEpilogueCfg (some .decode) [] [] (encodeValues env) (encodeV (bitsV y)))
    (2 * y.length + (encodeValues env).length + 4) = _
  rw [← prologue_encoded_bits y]
  have hOpen := bitsEpilogueRunFrom_one
    (step_decode_open [] [] (encodeValues env)
      (y.flatMap bitBlock ++ [.close]))
  have hDecode := decode_blocks y [.close] [] []
    (encodeValues env)
  have hClose := bitsEpilogueRunFrom_one
    (step_decode_close (y.reverse ++ []) []
      (encodeValues env))
  have hReverse := reverse_bits (y.reverse ++ []) []
    (encodeValues env)
  have hSwitch := bitsEpilogueRunFrom_one
    (step_reverse_nil ((y.reverse ++ []).reverse ++ [])
      (encodeValues env))
  have hClear := clear_tokens (encodeValues env) ((y.reverse ++ []).reverse ++ [])
  have hHalt := bitsEpilogueRunFrom_one
    (step_clear_nil ((y.reverse ++ []).reverse ++ []))
  have h := bitsEpilogueRunFrom_add hOpen
    (bitsEpilogueRunFrom_add hDecode
      (bitsEpilogueRunFrom_add hClose
        (bitsEpilogueRunFrom_add hReverse
          (bitsEpilogueRunFrom_add hSwitch
            (bitsEpilogueRunFrom_add hClear hHalt)))))
  have ht : 1 + (y.length + (1 + (y.length +
      (1 + ((encodeValues env).length + 1))))) =
      2 * y.length + (encodeValues env).length + 4 := by omega
  rw [← ht]
  change _ = some (bitsEpilogueCfg none [] y [] [])
  simpa only [List.append_nil, List.length_reverse, List.reverse_reverse] using h

/-- Compatibility specialization.  The former bit-block-only clear path was
replaced by the generic token drain needed by compiled programs. -/
theorem bitsEpilogue_run (y : List Bool) :
    machineRun bitsEpilogue
      (dataStacks [] [] [bitsV y] [bitsV y] [] [] 0)
      (2 * y.length + (encodeV (bitsV y)).length + 4) =
    some (haltCfg bitsEpilogue (finalStacks dataLayout (Equiv.refl Bool) y)) := by
  simpa using bitsEpilogue_run_general [bitsV y] y

private theorem total_dataLayout_eq_epilogue (s : Stacks dataLayout) :
    total dataLayout s =
      (s .input).length + (s .output).length + (s .env).length +
        (s .values).length + (s .restore).length + (s .copy).length +
        (s .depth).length := by
  classical
  have huniv : (@Finset.univ DataKey dataLayout.fintypeK : Finset DataKey) =
      {.input, .output, .env, .values, .restore, .copy, .depth} := by
    ext k
    cases k <;> decide
  simp [total, huniv, dataLayout]
  omega

private theorem total_update_balance {L : Layout} (s : Stacks L) (k : L.K)
    (xs : List (L.Γ k)) :
    total L (Function.update s k xs) + (s k).length = total L s + xs.length := by
  classical
  let f : L.K → Nat := fun q => (s q).length
  have hfun : (fun q => ((Function.update s k xs) q).length) =
      Function.update f k xs.length := by
    funext q
    by_cases hq : q = k
    · subst q
      simp [f]
    · simp [hq, f]
  simp only [total, hfun]
  rw [Finset.sum_update_of_mem (Finset.mem_univ k)]
  rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ k)]
  simp only [Finset.sdiff_singleton_eq_erase, f]
  omega

private theorem total_update_le {L : Layout} (s : Stacks L) (k : L.K)
    (xs : List (L.Γ k)) (hxs : xs.length ≤ (s k).length) :
    total L (Function.update s k xs) ≤ total L s := by
  have h := total_update_balance s k xs
  omega

private theorem total_update_saves_one {L : Layout} (s : Stacks L) (k : L.K)
    (xs : List (L.Γ k)) (hxs : xs.length + 1 ≤ (s k).length) :
    total L (Function.update s k xs) + 1 ≤ total L s := by
  have h := total_update_balance s k xs
  omega

private theorem total_values_to_input_le (s : Stacks dataLayout)
    (tail : List VTok) (b : Bool)
    (h : tail.length + 1 ≤ (s DataKey.values).length) :
    total dataLayout
      (Function.update (Function.update s DataKey.values tail)
        DataKey.input (b :: s DataKey.input)) ≤ total dataLayout s := by
  have hi := total_update_balance (Function.update s DataKey.values tail)
    DataKey.input (b :: s DataKey.input)
  simp [Function.update] at hi
  have hiEq : total dataLayout
      (Function.update (Function.update s DataKey.values tail)
        DataKey.input (b :: s DataKey.input)) =
      total dataLayout (Function.update s DataKey.values tail) + 1 := by
    omega
  have hvLe : total dataLayout (Function.update s DataKey.values tail) + 1 ≤
      total dataLayout s := by
    exact total_update_saves_one s DataKey.values tail h
  exact hiEq.le.trans hvLe

private theorem total_bif_cfg_le (p : Bool) (a b : BitsEpilogueCfg) (n : Nat)
    (ha : total dataLayout a.stk ≤ n) (hb : total dataLayout b.stk ≤ n) :
    total dataLayout (bif p then a else b).stk ≤ n := by
  cases p <;> assumption

private theorem total_bif_stacks_le (p : Bool) (a b : Stacks dataLayout) (n : Nat)
    (ha : total dataLayout a ≤ n) (hb : total dataLayout b ≤ n) :
    total dataLayout (bif p then a else b) ≤ n := by
  cases p <;> assumption

private theorem bif_cfg_stk (p : Bool) (a b : BitsEpilogueCfg) :
    (bif p then a else b).stk = bif p then a.stk else b.stk := by
  cases p <;> rfl

private theorem bitsEpilogue_step_total_le {c c' : BitsEpilogueCfg}
    (h : (compile bitsEpilogue).step c = some c') :
    total dataLayout c'.stk ≤ total dataLayout c.stk := by
  rcases c with ⟨l, var, s⟩
  change Stacks dataLayout at s
  cases l with
  | none => simp [Turing.TM2.step] at h
  | some l =>
      cases l with
      | reverse =>
          cases hi : s DataKey.input with
          | nil =>
              simp [bitsEpilogue, compile, dataLayout, DataKey.Alphabet,
                bitsEpilogueInit, Turing.TM2.step, Turing.TM2.stepAux, hi] at h
              have hc := Option.some.inj h
              subst c'
              rfl
          | cons b input =>
              simp [bitsEpilogue, compile, dataLayout, DataKey.Alphabet,
                bitsEpilogueInit,
                Turing.TM2.step, Turing.TM2.stepAux, hi] at h
              have hc := Option.some.inj h
              subst c'
              rw [total_dataLayout_eq_epilogue, total_dataLayout_eq_epilogue]
              simp [Function.update, hi]
              dsimp only [List.length]
              omega
      | decode =>
          cases hv : s DataKey.values with
          | nil =>
              simp [bitsEpilogue, compile, dataLayout, DataKey.Alphabet,
                BitsEpilogueVar.isListOpen, BitsEpilogueVar.isClose,
                Turing.TM2.step, Turing.TM2.stepAux, hv] at h
              have hc := Option.some.inj h
              subst c'
              rfl
          | cons t ts =>
              change List VTok at ts
              have htail : ts.tail.tail.tail.tail.length ≤ ts.length := by
                simp only [List.length_tail]
                omega
              cases t with
              | natOpen =>
                  simp [bitsEpilogue, consumeBitBlock, compile, dataLayout,
                    DataKey.Alphabet, BitsEpilogueVar.isListOpen,
                    BitsEpilogueVar.isClose, expectTok, readBit,
                    Turing.TM2.step, Turing.TM2.stepAux, hv] at h
                  have hc := Option.some.inj h
                  subst c'
                  simp only [Bool.cond_eq_ite]
                  repeat' first | split
                  all_goals
                    first
                    | apply total_values_to_input_le
                      rw [hv]
                      dsimp only [List.length]
                      exact Nat.add_le_add_right htail 1
                    | apply total_update_le
                      rw [hv]
                      dsimp only [List.length]
                      exact htail.trans (Nat.le_succ _)
              | listOpen =>
                  simp [bitsEpilogue, compile, dataLayout, DataKey.Alphabet,
                    BitsEpilogueVar.isListOpen, BitsEpilogueVar.isClose,
                    expectTok, Turing.TM2.step, Turing.TM2.stepAux, hv] at h
                  have hc := Option.some.inj h
                  subst c'
                  rw [total_dataLayout_eq_epilogue, total_dataLayout_eq_epilogue]
                  simp [Function.update, hv]
              | bit b =>
                  simp [bitsEpilogue, consumeBitBlock, compile, dataLayout,
                    DataKey.Alphabet, BitsEpilogueVar.isListOpen,
                    BitsEpilogueVar.isClose, expectTok, readBit,
                    Turing.TM2.step, Turing.TM2.stepAux, hv] at h
                  have hc := Option.some.inj h
                  subst c'
                  simp only [Bool.cond_eq_ite]
                  repeat' first | split
                  all_goals
                    first
                    | apply total_values_to_input_le
                      rw [hv]
                      dsimp only [List.length]
                      exact Nat.add_le_add_right htail 1
                    | apply total_update_le
                      rw [hv]
                      dsimp only [List.length]
                      exact htail.trans (Nat.le_succ _)
              | close =>
                  simp [bitsEpilogue, compile, dataLayout, DataKey.Alphabet,
                    BitsEpilogueVar.isListOpen, BitsEpilogueVar.isClose,
                    expectTok, Turing.TM2.step, Turing.TM2.stepAux, hv] at h
                  have hc := Option.some.inj h
                  subst c'
                  rw [total_dataLayout_eq_epilogue, total_dataLayout_eq_epilogue]
                  simp [Function.update, hv]
      | clear =>
          cases he : s DataKey.env with
          | nil =>
              simp [bitsEpilogue, compile, dataLayout, DataKey.Alphabet,
                Turing.TM2.step, Turing.TM2.stepAux, he] at h
              have hc := Option.some.inj h
              subst c'
              rfl
          | cons t ts =>
              simp [bitsEpilogue, compile, dataLayout, DataKey.Alphabet,
                Turing.TM2.step, Turing.TM2.stepAux, he] at h
              have hc := Option.some.inj h
              subst c'
              apply total_update_le
              rw [he]
              simp

private theorem bitsEpilogue_total_at (env : List V) (y : List Bool)
    (u : Nat) (c : BitsEpilogueCfg)
    (hrun : machineRun bitsEpilogue
      (dataStacks [] [] env [bitsV y] [] [] 0) u = some c) :
    total dataLayout c.stk ≤
      total dataLayout (dataStacks [] [] env [bitsV y] [] [] 0) := by
  induction u generalizing c with
  | zero =>
      rw [machineRun_zero] at hrun
      have hc := Option.some.inj hrun
      subst c
      rfl
  | succ u ih =>
      rw [machineRun_succ] at hrun
      cases hp : machineRun bitsEpilogue
          (dataStacks [] [] env [bitsV y] [] [] 0) u with
      | none => simp [hp] at hrun
      | some d =>
          have hstep : (compile bitsEpilogue).step d = some c := by
            simpa [hp] using hrun
          exact (bitsEpilogue_step_total_le hstep).trans (ih d hp)

theorem bitsEpilogue_exec_general (env : List V) (y : List Bool) :
    Exec bitsEpilogue
      (dataStacks [] [] env [bitsV y] [] [] 0)
      (finalStacks dataLayout (Equiv.refl Bool) y)
      (2 * y.length + (encodeValues env).length + 4)
      (total dataLayout (dataStacks [] [] env [bitsV y] [] [] 0)) := by
  constructor
  · exact bitsEpilogue_run_general env y
  · intro u c hrun
    exact bitsEpilogue_total_at env y u c hrun

theorem bitsEpilogue_exec (y : List Bool) :
    Exec bitsEpilogue
      (dataStacks [] [] [bitsV y] [bitsV y] [] [] 0)
      (finalStacks dataLayout (Equiv.refl Bool) y)
      (2 * y.length + (encodeV (bitsV y)).length + 4)
      (2 * (encodeV (bitsV y)).length) := by
  have h := bitsEpilogue_exec_general [bitsV y] y
  have htotal : total dataLayout
      (dataStacks [] [] [bitsV y] [bitsV y] [] [] 0) =
      2 * (encodeV (bitsV y)).length := by
    simp [dataStacks_total, encodedValuesSize]
    omega
  rw [htotal] at h
  simpa using h

theorem bitsEpilogue_run_after_halt_general (env : List V) (y : List Bool) :
    machineRun bitsEpilogue
      (dataStacks [] [] env [bitsV y] [] [] 0)
      (2 * y.length + (encodeValues env).length + 5) = none := by
  rw [show 2 * y.length + (encodeValues env).length + 5 =
      (2 * y.length + (encodeValues env).length + 4) + 1 by omega,
    machineRun_succ, bitsEpilogue_run_general]
  rfl

theorem bitsEpilogue_run_after_halt (y : List Bool) :
    machineRun bitsEpilogue
      (dataStacks [] [] [bitsV y] [bitsV y] [] [] 0)
      (2 * y.length + (encodeV (bitsV y)).length + 5) = none := by
  simpa using bitsEpilogue_run_after_halt_general [bitsV y] y

end RegisterAutomata.PSpace.Lang.Runtime
