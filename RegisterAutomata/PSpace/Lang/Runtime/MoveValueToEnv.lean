import RegisterAutomata.PSpace.Lang.Runtime.VMLayoutLift
import RegisterAutomata.PSpace.Lang.Runtime.VMDataRefinement

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

inductive MoveValueToEnvLabel
  | scan
  | emit
  deriving Fintype, DecidableEq

structure MoveValueToEnvVar where
  tok : Option VTok
  nonempty : Bool
  deriving Fintype, DecidableEq, Inhabited

private def moveValueToEnvInit : MoveValueToEnvVar := ⟨none, false⟩

private def MoveValueToEnvVar.isOpen : MoveValueToEnvVar -> Bool
  | ⟨some .natOpen, _⟩ | ⟨some .listOpen, _⟩ => true
  | _ => false

private def MoveValueToEnvVar.isClose : MoveValueToEnvVar -> Bool
  | ⟨some .close, _⟩ => true
  | _ => false

/-- Finite, input-independent scanner moving one self-delimiting value from
`values` to the head of `env`.  `restore` holds the reversed token prefix. -/
def moveValueToEnvDataProg : Prog dataLayout where
  Label := MoveValueToEnvLabel
  Var := MoveValueToEnvVar
  main := .scan
  initial := moveValueToEnvInit
  code
    | .scan => by
        let nextScan : TM2.Stmt dataLayout.Γ MoveValueToEnvLabel MoveValueToEnvVar :=
          .load (fun _ => moveValueToEnvInit) (.goto fun _ => .scan)
        let nextEmit : TM2.Stmt dataLayout.Γ MoveValueToEnvLabel MoveValueToEnvVar :=
          .load (fun _ => moveValueToEnvInit) (.goto fun _ => .emit)
        let close : TM2.Stmt dataLayout.Γ MoveValueToEnvLabel MoveValueToEnvVar :=
          .pop DataKey.depth (fun var _ => var)
            (.peek DataKey.depth (fun var top => ⟨var.tok, top.isSome⟩)
              (.branch (fun var => var.nonempty) nextScan nextEmit))
        let afterToken : TM2.Stmt dataLayout.Γ MoveValueToEnvLabel MoveValueToEnvVar :=
          .branch MoveValueToEnvVar.isOpen
            (.push DataKey.depth (fun _ => ()) nextScan)
            (.branch MoveValueToEnvVar.isClose close nextScan)
        exact .peek DataKey.values (fun _ tok => ⟨tok, false⟩)
          (.branch (fun var => var.tok.isSome)
            (.pop DataKey.values (fun var _ => var)
              (.push DataKey.restore (fun var => var.tok.getD .close) afterToken))
            (.load (fun _ => moveValueToEnvInit) .halt))
    | .emit =>
        .peek DataKey.restore (fun _ tok => ⟨tok, false⟩)
          (.branch (fun var => var.tok.isSome)
            (.pop DataKey.restore (fun var _ => var)
              (.push DataKey.env (fun var => var.tok.getD .close)
                (.load (fun _ => moveValueToEnvInit)
                  (.goto fun _ => .emit))))
            (.load (fun _ => moveValueToEnvInit) .halt))

private def moveValueToEnvStacks (input output : List Bool)
    (env values restore : List VTok) (depth : List Unit) : Stacks dataLayout
  | .input => input
  | .output => output
  | .env => env
  | .values => values
  | .restore => restore
  | .copy => []
  | .depth => depth

abbrev MoveValueToEnvCfg := (compile moveValueToEnvDataProg).Cfg

private def moveValueToEnvCfg (label : Option MoveValueToEnvLabel)
    (input output : List Bool) (env values restore : List VTok)
    (depth : List Unit) : MoveValueToEnvCfg where
  l := label
  var := moveValueToEnvInit
  stk := moveValueToEnvStacks input output env values restore depth

private theorem step_scan_open (tok : VTok)
    (htok : tok = .natOpen ∨ tok = .listOpen)
    (input output : List Bool) (env values restore : List VTok)
    (depth : List Unit) :
    (compile moveValueToEnvDataProg).step
      (moveValueToEnvCfg (some .scan) input output env (tok :: values) restore depth) =
    some (moveValueToEnvCfg (some .scan) input output env values
      (tok :: restore) (() :: depth)) := by
  rcases htok with rfl | rfl <;>
    simp [moveValueToEnvDataProg, moveValueToEnvCfg, moveValueToEnvStacks,
      moveValueToEnvInit, MoveValueToEnvVar.isOpen, MoveValueToEnvVar.isClose,
      compile, dataLayout, DataKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext key <;> cases key <;> rfl

private theorem step_scan_bit (bit : Bool) (input output : List Bool)
    (env values restore : List VTok) (depth : List Unit) :
    (compile moveValueToEnvDataProg).step
      (moveValueToEnvCfg (some .scan) input output env (.bit bit :: values)
        restore depth) =
    some (moveValueToEnvCfg (some .scan) input output env values
      (.bit bit :: restore) depth) := by
  simp [moveValueToEnvDataProg, moveValueToEnvCfg, moveValueToEnvStacks,
    moveValueToEnvInit, MoveValueToEnvVar.isOpen, MoveValueToEnvVar.isClose,
    compile, dataLayout, DataKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_scan_close_nested (input output : List Bool)
    (env values restore : List VTok) (depth : List Unit) :
    (compile moveValueToEnvDataProg).step
      (moveValueToEnvCfg (some .scan) input output env (.close :: values)
        restore (() :: () :: depth)) =
    some (moveValueToEnvCfg (some .scan) input output env values
      (.close :: restore) (() :: depth)) := by
  simp [moveValueToEnvDataProg, moveValueToEnvCfg, moveValueToEnvStacks,
    moveValueToEnvInit, MoveValueToEnvVar.isOpen, MoveValueToEnvVar.isClose,
    compile, dataLayout, DataKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_scan_close_root (input output : List Bool)
    (env values restore : List VTok) :
    (compile moveValueToEnvDataProg).step
      (moveValueToEnvCfg (some .scan) input output env (.close :: values)
        restore [()]) =
    some (moveValueToEnvCfg (some .emit) input output env values
      (.close :: restore) []) := by
  simp [moveValueToEnvDataProg, moveValueToEnvCfg, moveValueToEnvStacks,
    moveValueToEnvInit, MoveValueToEnvVar.isOpen, MoveValueToEnvVar.isClose,
    compile, dataLayout, DataKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_emit_cons (tok : VTok) (input output : List Bool)
    (env values restore : List VTok) :
    (compile moveValueToEnvDataProg).step
      (moveValueToEnvCfg (some .emit) input output env values (tok :: restore) []) =
    some (moveValueToEnvCfg (some .emit) input output (tok :: env) values
      restore []) := by
  simp [moveValueToEnvDataProg, moveValueToEnvCfg, moveValueToEnvStacks,
    moveValueToEnvInit, compile, dataLayout, DataKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_emit_nil (input output : List Bool) (env values : List VTok) :
    (compile moveValueToEnvDataProg).step
      (moveValueToEnvCfg (some .emit) input output env values [] []) =
    some (moveValueToEnvCfg none input output env values [] []) := by
  simp [moveValueToEnvDataProg, moveValueToEnvCfg, moveValueToEnvStacks,
    moveValueToEnvInit, compile, dataLayout, DataKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  rfl

private def moveValueToEnvRunFrom (cfg : MoveValueToEnvCfg) (time : Nat) :
    Option MoveValueToEnvCfg :=
  (fun current => current.bind (compile moveValueToEnvDataProg).step)^[time] (some cfg)

private theorem runFrom_one {a b : MoveValueToEnvCfg}
    (step : (compile moveValueToEnvDataProg).step a = some b) :
    moveValueToEnvRunFrom a 1 = some b := by
  simpa [moveValueToEnvRunFrom] using step

private theorem runFrom_add {a b c : MoveValueToEnvCfg} {m n : Nat}
    (left : moveValueToEnvRunFrom a m = some b)
    (right : moveValueToEnvRunFrom b n = some c) :
    moveValueToEnvRunFrom a (m + n) = some c := by
  rw [moveValueToEnvRunFrom, Nat.add_comm, Function.iterate_add_apply]
  rw [show (fun current => current.bind (compile moveValueToEnvDataProg).step)^[m]
      (some a) = some b by simpa [moveValueToEnvRunFrom] using left]
  simpa [moveValueToEnvRunFrom] using right

private theorem scanBits_nested (bits : List Bool) (tail : List VTok)
    (input output : List Bool) (env restore : List VTok) (depth : List Unit) :
    moveValueToEnvRunFrom
      (moveValueToEnvCfg (some .scan) input output env
        (bits.map VTok.bit ++ tail) restore (() :: depth)) bits.length =
    some (moveValueToEnvCfg (some .scan) input output env tail
      ((bits.map VTok.bit).reverse ++ restore) (() :: depth)) := by
  induction bits generalizing restore with
  | nil => simp [moveValueToEnvRunFrom, moveValueToEnvCfg]
  | cons bit bits ih =>
      simp only [List.map_cons, List.cons_append, List.length_cons]
      rw [show bits.length + 1 = 1 + bits.length by omega]
      apply runFrom_add
      · exact runFrom_one (step_scan_bit bit input output env _ restore (() :: depth))
      · simpa [List.reverse_cons, List.append_assoc] using ih (.bit bit :: restore)

mutual
  private theorem scanV_nested (value : V) (tail : List VTok)
      (input output : List Bool) (env restore : List VTok) (depth : List Unit) :
      moveValueToEnvRunFrom
        (moveValueToEnvCfg (some .scan) input output env
          (encodeV value ++ tail) restore (() :: depth)) (encodeV value).length =
      some (moveValueToEnvCfg (some .scan) input output env tail
        ((encodeV value).reverse ++ restore) (() :: depth)) := by
    cases value with
    | nat n =>
        have hopen := runFrom_one (step_scan_open .natOpen (Or.inl rfl)
          input output env (encodeNatPayload n ++ .close :: tail) restore (() :: depth))
        have hbits := scanBits_nested (BinaryCodec.writeNat n) (.close :: tail)
          input output env (.natOpen :: restore) (() :: depth)
        have hclose := runFrom_one (step_scan_close_nested input output env tail
          ((encodeNatPayload n).reverse ++ .natOpen :: restore) depth)
        have run := runFrom_add hopen (runFrom_add hbits hclose)
        simpa [encodeV, encodeNatPayload, List.reverse_append, List.append_assoc,
          Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using run
    | list values =>
        have hopen := runFrom_one (step_scan_open .listOpen (Or.inr rfl)
          input output env (values.flatMap encodeV ++ .close :: tail) restore (() :: depth))
        have hvalues := scanValues_nested values (.close :: tail) input output env
          (.listOpen :: restore) (() :: depth)
        have hclose := runFrom_one (step_scan_close_nested input output env tail
          ((values.flatMap encodeV).reverse ++ .listOpen :: restore) depth)
        have run := runFrom_add hopen (runFrom_add hvalues hclose)
        simpa [encodeV, List.reverse_append, List.append_assoc,
          Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using run

  private theorem scanValues_nested (values : List V) (tail : List VTok)
      (input output : List Bool) (env restore : List VTok) (depth : List Unit) :
      moveValueToEnvRunFrom
        (moveValueToEnvCfg (some .scan) input output env
          (values.flatMap encodeV ++ tail) restore (() :: depth))
        (values.flatMap encodeV).length =
      some (moveValueToEnvCfg (some .scan) input output env tail
        ((values.flatMap encodeV).reverse ++ restore) (() :: depth)) := by
    cases values with
    | nil => simp [moveValueToEnvRunFrom, moveValueToEnvCfg]
    | cons value values =>
        simp only [List.flatMap_cons, List.length_append]
        apply runFrom_add
        · simpa [List.append_assoc] using
            scanV_nested value (values.flatMap encodeV ++ tail)
              input output env restore depth
        · simpa [List.reverse_append, List.append_assoc] using
            scanValues_nested values tail input output env
              ((encodeV value).reverse ++ restore) depth
end

private theorem scanV_root (value : V) (tail : List VTok)
    (input output : List Bool) (env : List VTok) :
    moveValueToEnvRunFrom
      (moveValueToEnvCfg (some .scan) input output env
        (encodeV value ++ tail) [] []) (encodeV value).length =
    some (moveValueToEnvCfg (some .emit) input output env tail
      (encodeV value).reverse []) := by
  cases value with
  | nat n =>
      have hopen := runFrom_one (step_scan_open .natOpen (Or.inl rfl)
        input output env (encodeNatPayload n ++ .close :: tail) [] [])
      have hbits := scanBits_nested (BinaryCodec.writeNat n) (.close :: tail)
        input output env [.natOpen] []
      have hclose := runFrom_one (step_scan_close_root input output env tail
        ((encodeNatPayload n).reverse ++ [.natOpen]))
      have run := runFrom_add hopen (runFrom_add hbits hclose)
      simpa [encodeV, encodeNatPayload, List.reverse_append, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using run
  | list values =>
      have hopen := runFrom_one (step_scan_open .listOpen (Or.inr rfl)
        input output env (values.flatMap encodeV ++ .close :: tail) [] [])
      have hvalues := scanValues_nested values (.close :: tail)
        input output env [.listOpen] []
      have hclose := runFrom_one (step_scan_close_root input output env tail
        ((values.flatMap encodeV).reverse ++ [.listOpen]))
      have run := runFrom_add hopen (runFrom_add hvalues hclose)
      simpa [encodeV, List.reverse_append, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using run

private theorem emit_all (restore : List VTok) (input output : List Bool)
    (env values : List VTok) :
    moveValueToEnvRunFrom
      (moveValueToEnvCfg (some .emit) input output env values restore [])
      restore.length =
    some (moveValueToEnvCfg (some .emit) input output
      (restore.reverse ++ env) values [] []) := by
  induction restore generalizing env with
  | nil => simp [moveValueToEnvRunFrom, moveValueToEnvCfg]
  | cons tok restore ih =>
      rw [List.length_cons, show restore.length + 1 = 1 + restore.length by omega]
      apply runFrom_add
      · exact runFrom_one (step_emit_cons tok input output env values restore)
      · simpa [List.reverse_cons, List.append_assoc] using ih (tok :: env)

private theorem dataStacks_moveValueToEnv (input output : List Bool)
    (env values : List V) :
    dataStacks input output env values [] [] 0 =
      moveValueToEnvStacks input output (encodeValues env) (encodeValues values) [] [] := by
  funext key
  cases key <;> simp [dataStacks, moveValueToEnvStacks] <;> rfl

theorem moveValueToEnvDataProg_run (value : V) (tail env : List V)
    (input output : List Bool) :
    machineRun moveValueToEnvDataProg
      (dataStacks input output env (value :: tail) [] [] 0)
      (2 * (encodeV value).length + 1) =
    some (haltCfg moveValueToEnvDataProg
      (dataStacks input output (value :: env) tail [] [] 0)) := by
  rw [dataStacks_moveValueToEnv, dataStacks_moveValueToEnv]
  change moveValueToEnvRunFrom
    (moveValueToEnvCfg (some .scan) input output (encodeValues env)
      (encodeV value ++ encodeValues tail) [] [])
    (2 * (encodeV value).length + 1) = _
  have hscan := scanV_root value (encodeValues tail) input output (encodeValues env)
  have hemit := emit_all (encodeV value).reverse input output
    (encodeValues env) (encodeValues tail)
  have hemit' : moveValueToEnvRunFrom
      (moveValueToEnvCfg (some .emit) input output (encodeValues env)
        (encodeValues tail) (encodeV value).reverse [])
      (encodeV value).length =
    some (moveValueToEnvCfg (some .emit) input output
      (encodeV value ++ encodeValues env) (encodeValues tail) [] []) := by
    simpa using hemit
  have hhalt := runFrom_one (step_emit_nil input output
    (encodeV value ++ encodeValues env) (encodeValues tail))
  have run := runFrom_add hscan (runFrom_add hemit' hhalt)
  have htime : (encodeV value).length + ((encodeV value).length + 1) =
      2 * (encodeV value).length + 1 := by omega
  rw [← htime]
  change moveValueToEnvRunFrom
    (moveValueToEnvCfg (some .scan) input output (encodeValues env)
      (encodeV value ++ encodeValues tail) [] [])
    ((encodeV value).length + ((encodeV value).length + 1)) =
    some (moveValueToEnvCfg none input output
      (encodeV value ++ encodeValues env) (encodeValues tail) [] [])
  exact run

theorem moveValueToEnvDataProg_after_halt (value : V) (tail env : List V)
    (input output : List Bool) :
    machineRun moveValueToEnvDataProg
      (dataStacks input output env (value :: tail) [] [] 0)
      (2 * (encodeV value).length + 2) = none := by
  rw [show 2 * (encodeV value).length + 2 =
      (2 * (encodeV value).length + 1) + 1 by omega,
    machineRun_succ, moveValueToEnvDataProg_run]
  rfl

private theorem total_dataLayout_eq_move (s : Stacks dataLayout) :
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

private theorem move_open_arith {α β : Type} (tok : α) (unit : β)
    (a b c d f : Nat) (restore : List α) (depth : List β) :
    a + b + c + d + (tok :: restore).length + f + (unit :: depth).length ≤
      a + b + c + (d + 1) + restore.length + f + depth.length + 1 := by
  simp
  omega

private theorem move_flat_arith {α : Type} (tok : α)
    (a b c d f g : Nat) (restore : List α) :
    a + b + c + d + (tok :: restore).length + f + g ≤
      a + b + c + (d + 1) + restore.length + f + g + 1 := by
  simp
  omega

private theorem move_close_empty_arith {α β : Type} (tok : α)
    (a b c d f : Nat) (restore : List α) :
    a + b + c + d + (tok :: restore).length + f + ([] : List β).length ≤
      a + b + c + (d + 1) + restore.length + f + ([] : List β).length + 1 := by
  simp
  omega

private theorem move_close_last_arith {α β : Type} (tok : α) (head : β)
    (a b c d f : Nat) (restore : List α) :
    a + b + c + d + (tok :: restore).length + f + ([] : List β).length ≤
      a + b + c + (d + 1) + restore.length + f + [head].length + 1 := by
  simp
  omega

private theorem move_close_nested_arith {α β : Type} (tok : α) (h₁ h₂ : β)
    (a b c d f : Nat) (restore : List α) (depth : List β) :
    a + b + c + d + (tok :: restore).length + f + (h₂ :: depth).length ≤
      a + b + c + (d + 1) + restore.length + f +
        (h₁ :: h₂ :: depth).length + 1 := by
  simp
  omega

private theorem move_emit_arith {α : Type} (tok : α)
    (a b d f g : Nat) (env restore : List α) :
    a + b + (tok :: env).length + d + restore.length + f + g ≤
      a + b + env.length + d + (tok :: restore).length + f + g + 1 := by
  simp
  omega

private theorem move_step_growth {cfg next : MoveValueToEnvCfg}
    (step : (compile moveValueToEnvDataProg).step cfg = some next) :
    total dataLayout next.stk ≤ total dataLayout cfg.stk + 1 := by
  rcases cfg with ⟨label, var, s⟩
  change Stacks dataLayout at s
  cases label with
  | none => simp [Turing.TM2.step] at step
  | some label =>
      cases label with
      | scan =>
          cases hvalues : s DataKey.values with
          | nil =>
              simp [moveValueToEnvDataProg, compile, dataLayout, DataKey.Alphabet,
                Turing.TM2.step, Turing.TM2.stepAux, hvalues] at step
              have hnext := Option.some.inj step
              subst next
              change total dataLayout s ≤ total dataLayout s + 1
              omega
          | cons tok values =>
              cases tok with
              | natOpen =>
                  simp [moveValueToEnvDataProg, compile, dataLayout, DataKey.Alphabet,
                    MoveValueToEnvVar.isOpen, MoveValueToEnvVar.isClose,
                    Turing.TM2.step, Turing.TM2.stepAux, hvalues] at step
                  have hnext := Option.some.inj step
                  subst next
                  rw [total_dataLayout_eq_move, total_dataLayout_eq_move]
                  simp [Function.update, hvalues]
                  exact move_open_arith .natOpen () _ _ _ _ _
                    (s DataKey.restore) (s DataKey.depth)
              | listOpen =>
                  simp [moveValueToEnvDataProg, compile, dataLayout, DataKey.Alphabet,
                    MoveValueToEnvVar.isOpen, MoveValueToEnvVar.isClose,
                    Turing.TM2.step, Turing.TM2.stepAux, hvalues] at step
                  have hnext := Option.some.inj step
                  subst next
                  rw [total_dataLayout_eq_move, total_dataLayout_eq_move]
                  simp [Function.update, hvalues]
                  exact move_open_arith .listOpen () _ _ _ _ _
                    (s DataKey.restore) (s DataKey.depth)
              | bit bit =>
                  simp [moveValueToEnvDataProg, compile, dataLayout, DataKey.Alphabet,
                    MoveValueToEnvVar.isOpen, MoveValueToEnvVar.isClose,
                    Turing.TM2.step, Turing.TM2.stepAux, hvalues] at step
                  have hnext := Option.some.inj step
                  subst next
                  rw [total_dataLayout_eq_move, total_dataLayout_eq_move]
                  simp [Function.update, hvalues]
                  exact move_flat_arith (.bit bit) _ _ _ _ _ _
                    (s DataKey.restore)
              | close =>
                  cases hdepth : s DataKey.depth with
                  | nil =>
                      simp [moveValueToEnvDataProg, compile, dataLayout, DataKey.Alphabet,
                        MoveValueToEnvVar.isOpen, MoveValueToEnvVar.isClose,
                        Turing.TM2.step, Turing.TM2.stepAux, hvalues, hdepth] at step
                      have hnext := Option.some.inj step
                      subst next
                      rw [total_dataLayout_eq_move, total_dataLayout_eq_move]
                      simp [Function.update, hvalues, hdepth]
                      exact move_close_empty_arith (β := Unit) .close _ _ _ _ _
                        (s DataKey.restore)
                  | cons outerHead depth =>
                      cases depth with
                      | nil =>
                          simp [moveValueToEnvDataProg, compile, dataLayout,
                            DataKey.Alphabet, MoveValueToEnvVar.isOpen,
                            MoveValueToEnvVar.isClose, Turing.TM2.step,
                            Turing.TM2.stepAux, hvalues, hdepth] at step
                          have hnext := Option.some.inj step
                          subst next
                          rw [total_dataLayout_eq_move, total_dataLayout_eq_move]
                          simp [Function.update, hvalues, hdepth]
                          exact move_close_last_arith .close outerHead _ _ _ _ _
                            (s DataKey.restore)
                      | cons innerHead depth =>
                          simp [moveValueToEnvDataProg, compile, dataLayout,
                            DataKey.Alphabet, MoveValueToEnvVar.isOpen,
                            MoveValueToEnvVar.isClose, Turing.TM2.step,
                            Turing.TM2.stepAux, hvalues, hdepth] at step
                          have hnext := Option.some.inj step
                          subst next
                          rw [total_dataLayout_eq_move, total_dataLayout_eq_move]
                          simp [Function.update, hvalues, hdepth]
                          exact move_close_nested_arith .close outerHead innerHead _ _ _ _ _
                            (s DataKey.restore) depth
      | emit =>
          cases hrestore : s DataKey.restore with
          | nil =>
              simp [moveValueToEnvDataProg, compile, dataLayout, DataKey.Alphabet,
                Turing.TM2.step, Turing.TM2.stepAux, hrestore] at step
              have hnext := Option.some.inj step
              subst next
              change total dataLayout s ≤ total dataLayout s + 1
              omega
          | cons tok restore =>
              simp [moveValueToEnvDataProg, compile, dataLayout, DataKey.Alphabet,
                Turing.TM2.step, Turing.TM2.stepAux, hrestore] at step
              have hnext := Option.some.inj step
              subst next
              rw [total_dataLayout_eq_move, total_dataLayout_eq_move]
              simp [Function.update, hrestore]
              exact move_emit_arith tok _ _ _ _ _ (s DataKey.env) restore

private theorem move_total_at (value : V) (tail env : List V)
    (input output : List Bool) (time : Nat) (cfg : MoveValueToEnvCfg)
    (run : machineRun moveValueToEnvDataProg
      (dataStacks input output env (value :: tail) [] [] 0) time = some cfg) :
    total dataLayout cfg.stk ≤
      total dataLayout (dataStacks input output env (value :: tail) [] [] 0) + time := by
  induction time generalizing cfg with
  | zero =>
      rw [machineRun_zero] at run
      have hcfg := Option.some.inj run
      subst cfg
      simp [startCfg]
  | succ time ih =>
      rw [machineRun_succ] at run
      cases hprefix : machineRun moveValueToEnvDataProg
          (dataStacks input output env (value :: tail) [] [] 0) time with
      | none => simp [hprefix] at run
      | some middle =>
          have hstep : (compile moveValueToEnvDataProg).step middle = some cfg := by
            simpa [hprefix] using run
          exact (move_step_growth hstep).trans (by
            have hmiddle := ih middle hprefix
            omega)

theorem moveValueToEnvDataProg_exec (value : V) (tail env : List V)
    (input output : List Bool) :
    Exec moveValueToEnvDataProg
      (dataStacks input output env (value :: tail) [] [] 0)
      (dataStacks input output (value :: env) tail [] [] 0)
      (2 * (encodeV value).length + 1)
      (total dataLayout (dataStacks input output env (value :: tail) [] [] 0) +
        (2 * (encodeV value).length + 1)) := by
  constructor
  · exact moveValueToEnvDataProg_run value tail env input output
  · intro time cfg run
    have htime : time ≤ 2 * (encodeV value).length + 1 := by
      by_contra hle
      have hlate : 2 * (encodeV value).length + 2 ≤ time := by omega
      have hnone := machineRun_none_of_le moveValueToEnvDataProg
        (dataStacks input output env (value :: tail) [] [] 0)
        (moveValueToEnvDataProg_after_halt value tail env input output) hlate
      rw [run] at hnone
      contradiction
    exact (move_total_at value tail env input output time cfg run).trans (by omega)

def moveValueToEnvProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  liftDataProg P moveValueToEnvDataProg

theorem moveValueToEnv_embed_boundary {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (input output : List Bool)
    (env values : List V) (frames : List (Frame P)) :
    embedDataStacks P (dataStacks input output env values [] [] 0)
        (encodeFrames P frames) =
      vmBoundaryStacks P input output env values frames := by
  funext key
  cases key <;>
    simp [embedDataStacks, dataStacks, vmBoundaryStacks, vmStacks, encodeValues]
  all_goals rfl

theorem moveValueToEnvProg_exec {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (value : V) (tail env : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    Exec (moveValueToEnvProg P)
      (vmBoundaryStacks P input output env (value :: tail) frames)
      (vmBoundaryStacks P input output (value :: env) tail frames)
      (2 * (encodeV value).length + 1)
      (total (vmLayout P)
        (vmBoundaryStacks P input output env (value :: tail) frames) +
        (2 * (encodeV value).length + 1)) := by
  have lifted := liftDataProg_exec P
    (moveValueToEnvDataProg_exec value tail env input output)
    (frames := encodeFrames P frames)
  rw [moveValueToEnv_embed_boundary P input output env (value :: tail) frames,
    moveValueToEnv_embed_boundary P input output (value :: env) tail frames] at lifted
  have hspace :
      total dataLayout (dataStacks input output env (value :: tail) [] [] 0) +
          (2 * (encodeV value).length + 1) + (encodeFrames P frames).length =
        total (vmLayout P)
          (vmBoundaryStacks P input output env (value :: tail) frames) +
          (2 * (encodeV value).length + 1) := by
    rw [vmBoundaryStacks_total_eq_data, encodeFrames_length]
    omega
  rw [hspace] at lifted
  exact lifted

theorem moveValueToEnvProg_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (value : V) (tail env : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    machineRun (moveValueToEnvProg P)
      (vmBoundaryStacks P input output env (value :: tail) frames)
      (2 * (encodeV value).length + 1) =
    some (haltCfg (moveValueToEnvProg P)
      (vmBoundaryStacks P input output (value :: env) tail frames)) :=
  (moveValueToEnvProg_exec P value tail env input output frames).1

theorem moveValueToEnvProg_after_halt {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (value : V) (tail env : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    machineRun (moveValueToEnvProg P)
      (vmBoundaryStacks P input output env (value :: tail) frames)
      (2 * (encodeV value).length + 2) = none := by
  rw [show 2 * (encodeV value).length + 2 =
      (2 * (encodeV value).length + 1) + 1 by omega,
    machineRun_succ, moveValueToEnvProg_run]
  rfl

end RegisterAutomata.PSpace.Lang.Runtime
