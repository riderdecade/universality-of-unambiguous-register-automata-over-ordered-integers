import RegisterAutomata.PSpace.Lang.Runtime.DataEncoding

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

inductive PrologueLabel
  | reverse
  | emit
  deriving Fintype, DecidableEq

def bitBlock (b : Bool) : List VTok :=
  [.natOpen, .bit true, .bit false, .bit b, .close]

@[simp] theorem bitBlock_eq_encodeV (b : Bool) :
    bitBlock b = encodeV (.nat (if b then 1 else 0)) := by
  cases b <;>
    norm_num [bitBlock, encodeV, encodeNatPayload, BinaryCodec.writeNat,
      BinaryBudget.width, BinaryCodec.payload]

def prologue : Prog dataLayout where
  Label := PrologueLabel
  Var := Option Bool
  main := .reverse
  initial := none
  code
    | .reverse =>
        TM2.Stmt.peek DataKey.input (fun _ a => a)
          (TM2.Stmt.branch Option.isSome
            (TM2.Stmt.pop DataKey.input (fun v _ => v)
              (TM2.Stmt.push DataKey.output (fun v => v.getD false)
                (TM2.Stmt.load (fun _ => none)
                  (TM2.Stmt.goto fun _ => .reverse))))
            (TM2.Stmt.push DataKey.env (fun _ => .close)
              (TM2.Stmt.load (fun _ => none)
                (TM2.Stmt.goto fun _ => .emit))))
    | .emit =>
        TM2.Stmt.peek DataKey.output (fun _ a => a)
          (TM2.Stmt.branch Option.isSome
            (TM2.Stmt.pop DataKey.output (fun v _ => v)
              (TM2.Stmt.push DataKey.env (fun _ => .close)
                (TM2.Stmt.push DataKey.env (fun v => .bit (v.getD false))
                  (TM2.Stmt.push DataKey.env (fun _ => .bit false)
                    (TM2.Stmt.push DataKey.env (fun _ => .bit true)
                      (TM2.Stmt.push DataKey.env (fun _ => .natOpen)
                        (TM2.Stmt.load (fun _ => none)
                          (TM2.Stmt.goto fun _ => .emit))))))))
            (TM2.Stmt.push DataKey.env (fun _ => .listOpen)
              (TM2.Stmt.load (fun _ => none) TM2.Stmt.halt)))

def prologueStacks (input output : List Bool) (env : List VTok) : Stacks dataLayout
  | .input => input
  | .output => output
  | .env => env
  | .values | .restore | .copy | .depth => []

abbrev PrologueCfg := (compile prologue).Cfg

def reverseCfg (input output : List Bool) : PrologueCfg where
  l := some .reverse
  var := none
  stk := prologueStacks input output []

def emitCfg (output : List Bool) (env : List VTok) : PrologueCfg where
  l := some .emit
  var := none
  stk := prologueStacks [] output env

def prologueDoneCfg (env : List VTok) : PrologueCfg :=
  haltCfg prologue (prologueStacks [] [] (.listOpen :: env))

@[simp] theorem prologue_step_reverse_cons (b : Bool) (input output : List Bool) :
    (compile prologue).step (reverseCfg (b :: input) output) =
      some (reverseCfg input (b :: output)) := by
  dsimp [prologue, reverseCfg, prologueStacks, compile, dataLayout, DataKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext k
  cases k <;> rfl

@[simp] theorem prologue_step_reverse_nil (output : List Bool) :
    (compile prologue).step (reverseCfg [] output) =
      some (emitCfg output [.close]) := by
  dsimp [prologue, reverseCfg, emitCfg, prologueStacks, compile, dataLayout, DataKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext k
  cases k <;> rfl

@[simp] theorem prologue_step_emit_cons (b : Bool) (output : List Bool)
    (env : List VTok) :
    (compile prologue).step (emitCfg (b :: output) env) =
      some (emitCfg output (bitBlock b ++ env)) := by
  dsimp [prologue, emitCfg, prologueStacks, bitBlock, compile, dataLayout, DataKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext k
  cases k <;> rfl

@[simp] theorem prologue_step_emit_nil (env : List VTok) :
    (compile prologue).step (emitCfg [] env) = some (prologueDoneCfg env) := by
  dsimp [prologue, emitCfg, prologueDoneCfg, prologueStacks, haltCfg, compile,
    dataLayout, DataKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext k
  cases k <;> rfl

def prologueAdvance (c : Option PrologueCfg) : Option PrologueCfg :=
  c.bind (compile prologue).step

def prologueRunFrom (c : PrologueCfg) (n : Nat) : Option PrologueCfg :=
  prologueAdvance^[n] (some c)

theorem prologueRunFrom_reverse (input output : List Bool) :
    prologueRunFrom (reverseCfg input output) input.length =
      some (reverseCfg [] (input.reverse ++ output)) := by
  induction input generalizing output with
  | nil => simp [prologueRunFrom, reverseCfg]
  | cons b input ih =>
      rw [List.length_cons]
      change prologueAdvance^[input.length + 1]
        (some (reverseCfg (b :: input) output)) = _
      rw [Function.iterate_succ_apply]
      simp only [prologueAdvance, prologue_step_reverse_cons, Option.bind_some]
      simpa [prologueRunFrom, List.reverse_cons, List.append_assoc] using
        ih (b :: output)

theorem prologueRunFrom_emit (output : List Bool) (env : List VTok) :
    prologueRunFrom (emitCfg output env) output.length =
      some (emitCfg [] (output.reverse.flatMap bitBlock ++ env)) := by
  induction output generalizing env with
  | nil => simp [prologueRunFrom, emitCfg]
  | cons b output ih =>
      rw [List.length_cons]
      change prologueAdvance^[output.length + 1]
        (some (emitCfg (b :: output) env)) = _
      rw [Function.iterate_succ_apply]
      simp only [prologueAdvance, prologue_step_emit_cons, Option.bind_some]
      simpa [prologueRunFrom, List.reverse_cons, List.flatMap_append,
        List.append_assoc] using
        ih (bitBlock b ++ env)

theorem initStacks_dataLayout (x : List Bool) :
    initStacks dataLayout (Equiv.refl Bool) x = prologueStacks x [] [] := by
  funext k
  cases k with
  | input =>
      simp only [initStacks, dataLayout, prologueStacks, dite_true]
      change List.map (fun b : Bool => b) x = x
      exact List.map_id x
  | output | env | values | restore | copy | depth =>
      simp [initStacks, dataLayout, prologueStacks]

theorem prologue_encoded_bits (x : List Bool) :
    .listOpen :: (x.flatMap bitBlock ++ [.close]) = encodeV (bitsV x) := by
  unfold bitsV
  simp only [encodeV]
  congr 2
  induction x with
  | nil => rfl
  | cons b x ih => simp [bitBlock_eq_encodeV, ih]

theorem prologue_run (x : List Bool) :
    machineRun prologue
      (initStacks dataLayout (Equiv.refl Bool) x) (2 * x.length + 2) =
      some (haltCfg prologue (dataStacks [] [] [bitsV x] [] [] [] 0)) := by
  rw [initStacks_dataLayout]
  change prologueAdvance^[2 * x.length + 2]
    (some (reverseCfg x [])) = _
  rw [show 2 * x.length + 2 = 1 + (x.length + (1 + x.length)) by omega]
  repeat' rw [Function.iterate_add_apply]
  have hr := prologueRunFrom_reverse x []
  unfold prologueRunFrom at hr
  rw [hr]
  simp only [List.append_nil]
  simp only [prologueAdvance, prologue_step_reverse_nil, Option.bind_some,
    Function.iterate_one]
  have he := prologueRunFrom_emit x.reverse [.close]
  unfold prologueRunFrom at he
  simp only [List.length_reverse, List.reverse_reverse] at he
  rw [he]
  simp only [prologue_step_emit_nil, Option.bind_some]
  unfold prologueDoneCfg
  congr 2
  funext k
  cases k <;>
    simp [prologueStacks, dataStacks, encodeValues, prologue_encoded_bits] <;> rfl

private def prologueWeight (s : Stacks dataLayout) : Nat :=
  5 * (s .input).length + 5 * (s .output).length + (s .env).length +
    (s .values).length + (s .restore).length + (s .copy).length +
    (s .depth).length

private def phaseCredit : Option PrologueLabel → Nat
  | some .reverse => 2
  | some .emit => 1
  | none => 0

private theorem total_dataLayout_eq (s : Stacks dataLayout) :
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

private theorem total_le_prologueWeight (s : Stacks dataLayout) :
    total dataLayout s ≤ prologueWeight s := by
  rw [total_dataLayout_eq]
  simp only [prologueWeight]
  omega

private theorem prologue_step_preserves_potential {c c' : PrologueCfg}
    (h : (compile prologue).step c = some c') :
    prologueWeight c'.stk + phaseCredit c'.l =
      prologueWeight c.stk + phaseCredit c.l := by
  rcases c with ⟨l, v, s⟩
  cases l with
  | none => simp [Turing.TM2.step] at h
  | some l =>
      cases l with
      | reverse =>
          cases hs : s DataKey.input with
          | nil =>
              simp [prologue, compile, dataLayout, DataKey.Alphabet,
                Turing.TM2.step, Turing.TM2.stepAux, hs] at h
              have hc := Option.some.inj h
              subst c'
              simp [prologueWeight, phaseCredit, Function.update]
              dsimp only [List.length]
              omega
          | cons b input =>
              simp [prologue, compile, dataLayout, DataKey.Alphabet,
                Turing.TM2.step, Turing.TM2.stepAux, hs] at h
              have hc := Option.some.inj h
              subst c'
              simp [prologueWeight, phaseCredit, Function.update, hs]
              dsimp only [List.length]
              omega
      | emit =>
          cases hs : s DataKey.output with
          | nil =>
              simp [prologue, compile, dataLayout, DataKey.Alphabet,
                Turing.TM2.step, Turing.TM2.stepAux, hs] at h
              have hc := Option.some.inj h
              subst c'
              simp [prologueWeight, phaseCredit, Function.update]
              dsimp only [List.length]
              omega
          | cons b output =>
              simp [prologue, compile, dataLayout, DataKey.Alphabet,
                Turing.TM2.step, Turing.TM2.stepAux, hs] at h
              have hc := Option.some.inj h
              subst c'
              simp [prologueWeight, phaseCredit, Function.update, hs]
              dsimp only [List.length]
              omega

private theorem prologue_potential_at (x : List Bool) (u : Nat) (c : PrologueCfg)
    (hrun : machineRun prologue
      (initStacks dataLayout (Equiv.refl Bool) x) u = some c) :
    prologueWeight c.stk + phaseCredit c.l = 5 * x.length + 2 := by
  induction u generalizing c with
  | zero =>
      rw [machineRun_zero] at hrun
      have hc := Option.some.inj hrun
      subst c
      rw [initStacks_dataLayout]
      simp [startCfg, prologue, prologueWeight, phaseCredit, prologueStacks]
      dsimp only [List.length]
      rfl
  | succ u ih =>
      rw [machineRun_succ] at hrun
      cases hp : machineRun prologue
          (initStacks dataLayout (Equiv.refl Bool) x) u with
      | none => simp [hp] at hrun
      | some d =>
          have hstep : (compile prologue).step d = some c := by
            simpa [hp] using hrun
          exact (prologue_step_preserves_potential hstep).trans (ih d hp)

theorem prologue_exec (x : List Bool) :
    Exec prologue
      (initStacks dataLayout (Equiv.refl Bool) x)
      (dataStacks [] [] [bitsV x] [] [] [] 0)
      (2 * x.length + 2) (5 * x.length + 2) := by
  constructor
  · exact prologue_run x
  · intro u c hrun
    have hp := prologue_potential_at x u c hrun
    have htotal := total_le_prologueWeight c.stk
    omega

theorem prologue_run_after_halt (x : List Bool) :
    machineRun prologue
      (initStacks dataLayout (Equiv.refl Bool) x) (2 * x.length + 3) = none := by
  rw [show 2 * x.length + 3 = (2 * x.length + 2) + 1 by omega,
    machineRun_succ, prologue_run]
  rfl

end RegisterAutomata.PSpace.Lang.Runtime
