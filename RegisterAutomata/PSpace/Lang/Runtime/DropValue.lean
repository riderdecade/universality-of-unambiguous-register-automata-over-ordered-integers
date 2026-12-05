import RegisterAutomata.PSpace.Lang.Runtime.DataEncoding

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

inductive DropTopValueLabel
  | scan
  deriving Fintype, DecidableEq

structure DropTopValueVar where
  tok : Option VTok
  nonempty : Bool
  deriving Fintype, DecidableEq, Inhabited

private def dropTopValueInit : DropTopValueVar := ⟨none, false⟩

private def DropTopValueVar.isOpen (var : DropTopValueVar) : Bool :=
  decide (var.tok = some .natOpen ∨ var.tok = some .listOpen)

private def DropTopValueVar.isClose (var : DropTopValueVar) : Bool :=
  decide (var.tok = some .close)

/-- Input-independent finite scanner that discards one complete self-delimiting
value from the `values` stack.  Only the finite token alphabet drives control. -/
def dropTopValueProg : Prog dataLayout where
  Label := DropTopValueLabel
  Var := DropTopValueVar
  main := .scan
  initial := dropTopValueInit
  code
    | .scan =>
        TM2.Stmt.peek DataKey.values (fun _ tok => ⟨tok, false⟩)
          (TM2.Stmt.branch (fun var => var.tok.isSome)
            (TM2.Stmt.branch DropTopValueVar.isOpen
              (TM2.Stmt.pop DataKey.values (fun var _ => var)
                (TM2.Stmt.push DataKey.depth (fun _ => ())
                  (TM2.Stmt.load (fun _ => dropTopValueInit)
                    (TM2.Stmt.goto fun _ => .scan))))
              (TM2.Stmt.branch DropTopValueVar.isClose
                (TM2.Stmt.pop DataKey.values (fun var _ => var)
                  (TM2.Stmt.pop DataKey.depth (fun var _ => var)
                    (TM2.Stmt.peek DataKey.depth
                      (fun var top => ⟨var.tok, top.isSome⟩)
                      (TM2.Stmt.branch (fun var => var.nonempty)
                        (TM2.Stmt.load (fun _ => dropTopValueInit)
                          (TM2.Stmt.goto fun _ => .scan))
                        (TM2.Stmt.load (fun _ => dropTopValueInit) TM2.Stmt.halt)))))
                (TM2.Stmt.pop DataKey.values (fun var _ => var)
                  (TM2.Stmt.load (fun _ => dropTopValueInit)
                    (TM2.Stmt.goto fun _ => .scan)))))
            (TM2.Stmt.load (fun _ => dropTopValueInit) TM2.Stmt.halt))

private def dropTopValueStacks (input output : List Bool) (env values : List VTok)
    (depth : List Unit) : Stacks dataLayout
  | .input => input
  | .output => output
  | .env => env
  | .values => values
  | .depth => depth
  | .restore | .copy => []

private abbrev DropTopValueCfg := (compile dropTopValueProg).Cfg

private def dropTopValueCfg (label : Option DropTopValueLabel)
    (input output : List Bool) (env values : List VTok) (depth : List Unit) :
    DropTopValueCfg where
  l := label
  var := dropTopValueInit
  stk := dropTopValueStacks input output env values depth

private theorem drop_step_open (tok : VTok)
    (htok : tok = .natOpen ∨ tok = .listOpen)
    (input output : List Bool) (env values : List VTok) (depth : List Unit) :
    (compile dropTopValueProg).step
      (dropTopValueCfg (some .scan) input output env (tok :: values) depth) =
    some (dropTopValueCfg (some .scan) input output env values (() :: depth)) := by
  rcases htok with rfl | rfl <;>
    simp [dropTopValueProg, dropTopValueCfg, dropTopValueStacks, dropTopValueInit,
      DropTopValueVar.isOpen, DropTopValueVar.isClose, compile, dataLayout,
      DataKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext key <;> cases key <;> rfl

private theorem drop_step_bit (bit : Bool) (input output : List Bool)
    (env values : List VTok) (depth : List Unit) :
    (compile dropTopValueProg).step
      (dropTopValueCfg (some .scan) input output env (.bit bit :: values) depth) =
    some (dropTopValueCfg (some .scan) input output env values depth) := by
  simp [dropTopValueProg, dropTopValueCfg, dropTopValueStacks, dropTopValueInit,
    DropTopValueVar.isOpen, DropTopValueVar.isClose, compile, dataLayout,
    DataKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem drop_step_close_nested (input output : List Bool)
    (env values : List VTok) (depth : List Unit) :
    (compile dropTopValueProg).step
      (dropTopValueCfg (some .scan) input output env (.close :: values)
        (() :: () :: depth)) =
    some (dropTopValueCfg (some .scan) input output env values (() :: depth)) := by
  simp [dropTopValueProg, dropTopValueCfg, dropTopValueStacks, dropTopValueInit,
    DropTopValueVar.isOpen, DropTopValueVar.isClose, compile, dataLayout,
    DataKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem drop_step_close_root (input output : List Bool)
    (env values : List VTok) :
    (compile dropTopValueProg).step
      (dropTopValueCfg (some .scan) input output env (.close :: values) [()]) =
    some (dropTopValueCfg none input output env values []) := by
  simp [dropTopValueProg, dropTopValueCfg, dropTopValueStacks, dropTopValueInit,
    DropTopValueVar.isOpen, DropTopValueVar.isClose, compile, dataLayout,
    DataKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private def dropRunFrom (cfg : DropTopValueCfg) (time : Nat) :
    Option DropTopValueCfg :=
  (fun current => current.bind (compile dropTopValueProg).step)^[time] (some cfg)

private theorem dropRunFrom_one {a b : DropTopValueCfg}
    (step : (compile dropTopValueProg).step a = some b) :
    dropRunFrom a 1 = some b := by
  simpa [dropRunFrom] using step

private theorem dropRunFrom_add {a b c : DropTopValueCfg} {n m : Nat}
    (left : dropRunFrom a n = some b) (right : dropRunFrom b m = some c) :
    dropRunFrom a (n + m) = some c := by
  rw [dropRunFrom, Nat.add_comm, Function.iterate_add_apply]
  rw [show (fun current => current.bind (compile dropTopValueProg).step)^[n]
      (some a) = some b by simpa [dropRunFrom] using left]
  simpa [dropRunFrom] using right

private theorem drop_scanBits (bits : List Bool) (tail : List VTok)
    (input output : List Bool) (env : List VTok) (depth : List Unit) :
    dropRunFrom
      (dropTopValueCfg (some .scan) input output env
        (bits.map VTok.bit ++ tail) (() :: depth)) bits.length =
    some (dropTopValueCfg (some .scan) input output env tail (() :: depth)) := by
  induction bits with
  | nil => simp [dropRunFrom, dropTopValueCfg]
  | cons bit bits ih =>
      simp only [List.map_cons, List.cons_append, List.length_cons]
      rw [show bits.length + 1 = 1 + bits.length by omega]
      apply dropRunFrom_add
      · exact dropRunFrom_one (drop_step_bit bit input output env _ (() :: depth))
      · exact ih

mutual
  private theorem drop_scanV_nested (value : V) (tail : List VTok)
      (input output : List Bool) (env : List VTok) (depth : List Unit) :
      dropRunFrom
        (dropTopValueCfg (some .scan) input output env (encodeV value ++ tail)
          (() :: depth)) (encodeV value).length =
      some (dropTopValueCfg (some .scan) input output env tail (() :: depth)) := by
    cases value with
    | nat n =>
        have hopen := dropRunFrom_one (drop_step_open .natOpen (Or.inl rfl)
          input output env (encodeNatPayload n ++ .close :: tail) (() :: depth))
        have hbits := drop_scanBits (BinaryCodec.writeNat n) (.close :: tail)
          input output env (() :: depth)
        have hclose := dropRunFrom_one
          (drop_step_close_nested input output env tail depth)
        have run := dropRunFrom_add hopen (dropRunFrom_add hbits hclose)
        simpa [encodeV, encodeNatPayload, Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using run
    | list values =>
        have hopen := dropRunFrom_one (drop_step_open .listOpen (Or.inr rfl)
          input output env (values.flatMap encodeV ++ .close :: tail) (() :: depth))
        have hvalues := drop_scanValues_nested values (.close :: tail)
          input output env (() :: depth)
        have hclose := dropRunFrom_one
          (drop_step_close_nested input output env tail depth)
        have run := dropRunFrom_add hopen (dropRunFrom_add hvalues hclose)
        simpa [encodeV, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using run

  private theorem drop_scanValues_nested (values : List V) (tail : List VTok)
      (input output : List Bool) (env : List VTok) (depth : List Unit) :
      dropRunFrom
        (dropTopValueCfg (some .scan) input output env
          (values.flatMap encodeV ++ tail) (() :: depth))
        (values.flatMap encodeV).length =
      some (dropTopValueCfg (some .scan) input output env tail (() :: depth)) := by
    cases values with
    | nil => simp [dropRunFrom, dropTopValueCfg]
    | cons value values =>
        simp only [List.flatMap_cons, List.length_append]
        apply dropRunFrom_add
        · simpa [List.append_assoc] using
            drop_scanV_nested value (values.flatMap encodeV ++ tail)
              input output env depth
        · exact drop_scanValues_nested values tail input output env depth
end

private theorem drop_scanV_root (value : V) (tail : List VTok)
    (input output : List Bool) (env : List VTok) :
    dropRunFrom
      (dropTopValueCfg (some .scan) input output env (encodeV value ++ tail) [])
      (encodeV value).length =
    some (dropTopValueCfg none input output env tail []) := by
  cases value with
  | nat n =>
      have hopen := dropRunFrom_one (drop_step_open .natOpen (Or.inl rfl)
        input output env (encodeNatPayload n ++ .close :: tail) [])
      have hbits := drop_scanBits (BinaryCodec.writeNat n) (.close :: tail)
        input output env []
      have hclose := dropRunFrom_one (drop_step_close_root input output env tail)
      have run := dropRunFrom_add hopen (dropRunFrom_add hbits hclose)
      simpa [encodeV, encodeNatPayload, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using run
  | list values =>
      have hopen := dropRunFrom_one (drop_step_open .listOpen (Or.inr rfl)
        input output env (values.flatMap encodeV ++ .close :: tail) [])
      have hvalues := drop_scanValues_nested values (.close :: tail)
        input output env []
      have hclose := dropRunFrom_one (drop_step_close_root input output env tail)
      have run := dropRunFrom_add hopen (dropRunFrom_add hvalues hclose)
      simpa [encodeV, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using run

theorem dropTopValue_run (value : V) (tail : List V)
    (input output : List Bool) (env : List V) :
    machineRun dropTopValueProg
      (dataStacks input output env (value :: tail) [] [] 0)
      (encodeV value).length =
    some (haltCfg dropTopValueProg
      (dataStacks input output env tail [] [] 0)) := by
  have hstart : dataStacks input output env (value :: tail) [] [] 0 =
      dropTopValueStacks input output (encodeValues env)
        (encodeV value ++ encodeValues tail) [] := by
    funext key
    cases key <;> simp [dataStacks, dropTopValueStacks, encodeValues_cons] <;> rfl
  have hfinal : dataStacks input output env tail [] [] 0 =
      dropTopValueStacks input output (encodeValues env) (encodeValues tail) [] := by
    funext key
    cases key <;> rfl
  rw [hstart, hfinal]
  change dropRunFrom
    (dropTopValueCfg (some .scan) input output (encodeValues env)
      (encodeV value ++ encodeValues tail) [])
    (encodeV value).length = _
  exact drop_scanV_root value (encodeValues tail) input output (encodeValues env)

theorem dropTopValue_run_after_halt (value : V) (tail : List V)
    (input output : List Bool) (env : List V) :
    machineRun dropTopValueProg
      (dataStacks input output env (value :: tail) [] [] 0)
      ((encodeV value).length + 1) = none := by
  rw [machineRun_succ, dropTopValue_run]
  rfl

private theorem total_dataLayout_eq_drop (s : Stacks dataLayout) :
    total dataLayout s =
      (s .input).length + (s .output).length + (s .env).length +
      (s .values).length + (s .restore).length +
      (s .copy).length + (s .depth).length := by
  classical
  have huniv : (@Finset.univ DataKey dataLayout.fintypeK : Finset DataKey) =
      {.input, .output, .env, .values, .restore, .copy, .depth} := by
    ext key
    cases key <;> decide
  simp [total, huniv, dataLayout]
  omega

private theorem drop_open_arith (a b c d e f g : Nat) :
    a + b + c + d + e + f + (g + 1) ≤
      a + b + c + (d + 1) + e + f + g := by
  omega

private theorem drop_close_root_arith (a b c d e f : Nat) :
    a + b + c + d + e + f + 0 ≤
      a + b + c + (d + 1) + e + f := by
  omega

private theorem drop_close_last_arith (a b c d e f : Nat) :
    a + b + c + d + e + f + 0 ≤
      a + b + c + (d + 1) + e + f + 1 := by
  omega

private theorem drop_close_nested_arith (a b c d e f g : Nat) :
    a + b + c + d + e + f + (g + 1) ≤
      a + b + c + (d + 1) + e + f + (g + 1 + 1) := by
  omega

private theorem drop_step_nonincrease {cfg next : DropTopValueCfg}
    (step : (compile dropTopValueProg).step cfg = some next) :
    total dataLayout next.stk ≤ total dataLayout cfg.stk := by
  rcases cfg with ⟨label, var, s⟩
  change Stacks dataLayout at s
  cases label with
  | none => simp [Turing.TM2.step] at step
  | some label =>
      cases label
      cases hvalues : s DataKey.values with
      | nil =>
          simp [dropTopValueProg, compile, dataLayout, DataKey.Alphabet,
            Turing.TM2.step, Turing.TM2.stepAux, hvalues] at step
          have hnext := Option.some.inj step
          subst next
          exact le_rfl
      | cons tok values =>
          cases tok with
          | natOpen =>
              simp [dropTopValueProg, compile, dataLayout, DataKey.Alphabet,
                DropTopValueVar.isOpen, DropTopValueVar.isClose,
                Turing.TM2.step, Turing.TM2.stepAux, hvalues] at step
              have hnext := Option.some.inj step
              subst next
              rw [total_dataLayout_eq_drop, total_dataLayout_eq_drop]
              simp [Function.update, hvalues]
              exact drop_open_arith _ _ _ _ _ _ _
          | listOpen =>
              simp [dropTopValueProg, compile, dataLayout, DataKey.Alphabet,
                DropTopValueVar.isOpen, DropTopValueVar.isClose,
                Turing.TM2.step, Turing.TM2.stepAux, hvalues] at step
              have hnext := Option.some.inj step
              subst next
              rw [total_dataLayout_eq_drop, total_dataLayout_eq_drop]
              simp [Function.update, hvalues]
              exact drop_open_arith _ _ _ _ _ _ _
          | bit bit =>
              simp [dropTopValueProg, compile, dataLayout, DataKey.Alphabet,
                DropTopValueVar.isOpen, DropTopValueVar.isClose,
                Turing.TM2.step, Turing.TM2.stepAux, hvalues] at step
              have hnext := Option.some.inj step
              subst next
              rw [total_dataLayout_eq_drop, total_dataLayout_eq_drop]
              simp [Function.update, hvalues]
          | close =>
              cases hdepth : s DataKey.depth with
              | nil =>
                  simp [dropTopValueProg, compile, dataLayout, DataKey.Alphabet,
                    DropTopValueVar.isOpen, DropTopValueVar.isClose,
                    Turing.TM2.step, Turing.TM2.stepAux, hvalues, hdepth] at step
                  have hnext := Option.some.inj step
                  subst next
                  rw [total_dataLayout_eq_drop, total_dataLayout_eq_drop]
                  simp [Function.update, hvalues, hdepth]
                  exact drop_close_root_arith _ _ _ _ _ _
              | cons _head depth =>
                  cases depth with
                  | nil =>
                      simp [dropTopValueProg, compile, dataLayout, DataKey.Alphabet,
                        DropTopValueVar.isOpen, DropTopValueVar.isClose,
                        Turing.TM2.step, Turing.TM2.stepAux, hvalues, hdepth] at step
                      have hnext := Option.some.inj step
                      subst next
                      rw [total_dataLayout_eq_drop, total_dataLayout_eq_drop]
                      simp [Function.update, hvalues, hdepth]
                      exact drop_close_last_arith _ _ _ _ _ _
                  | cons _head depth =>
                      simp [dropTopValueProg, compile, dataLayout, DataKey.Alphabet,
                        DropTopValueVar.isOpen, DropTopValueVar.isClose,
                        Turing.TM2.step, Turing.TM2.stepAux, hvalues, hdepth] at step
                      have hnext := Option.some.inj step
                      subst next
                      rw [total_dataLayout_eq_drop, total_dataLayout_eq_drop]
                      simp [Function.update, hvalues, hdepth]
                      exact drop_close_nested_arith _ _ _ _ _ _ _

private theorem drop_total_at (value : V) (tail : List V)
    (input output : List Bool) (env : List V) (time : Nat) (cfg : DropTopValueCfg)
    (run : machineRun dropTopValueProg
      (dataStacks input output env (value :: tail) [] [] 0) time = some cfg) :
    total dataLayout cfg.stk ≤
      total dataLayout (dataStacks input output env (value :: tail) [] [] 0) := by
  induction time generalizing cfg with
  | zero =>
      rw [machineRun_zero] at run
      have hcfg := Option.some.inj run
      subst cfg
      exact le_rfl
  | succ time ih =>
      rw [machineRun_succ] at run
      cases hprefix : machineRun dropTopValueProg
          (dataStacks input output env (value :: tail) [] [] 0) time with
      | none => simp [hprefix] at run
      | some previous =>
          have hstep : (compile dropTopValueProg).step previous = some cfg := by
            simpa [hprefix] using run
          exact (drop_step_nonincrease hstep).trans (ih previous hprefix)

theorem dropTopValue_exec (value : V) (tail : List V)
    (input output : List Bool) (env : List V) :
    Exec dropTopValueProg
      (dataStacks input output env (value :: tail) [] [] 0)
      (dataStacks input output env tail [] [] 0)
      (encodeV value).length
      (total dataLayout (dataStacks input output env (value :: tail) [] [] 0)) := by
  constructor
  · exact dropTopValue_run value tail input output env
  · intro time cfg run
    exact drop_total_at value tail input output env time cfg run

end RegisterAutomata.PSpace.Lang.Runtime
