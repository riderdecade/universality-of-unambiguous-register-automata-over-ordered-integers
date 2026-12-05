import RegisterAutomata.PSpace.Lang.Runtime.DropValue
import RegisterAutomata.PSpace.Lang.Runtime.PushLit
import RegisterAutomata.PSpace.Lang.Runtime.VMLayoutLift
import RegisterAutomata.PSpace.Lang.Runtime.VMDataRefinement
import RegisterAutomata.PSpace.Machine.Seq
import RegisterAutomata.PSpace.Machine.Snippet

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

abbrev IsNilEmptyBody : Prog dataLayout :=
  dropTopValueProg.seq (pushLitProg (.nat 1))

abbrev IsNilNonemptyBody : Prog dataLayout :=
  dropTopValueProg.seq (pushLitProg (.nat 0))

inductive IsNilDataLabel
  | select
  | empty (label : IsNilEmptyBody.Label)
  | nonempty (label : IsNilNonemptyBody.Label)
  | fail
  deriving Fintype, DecidableEq

inductive IsNilDataVar
  | select (tok : Option VTok)
  | empty (var : IsNilEmptyBody.Var)
  | nonempty (var : IsNilNonemptyBody.Var)
  deriving Fintype

noncomputable instance : DecidableEq IsNilDataVar := Classical.decEq _
instance : Inhabited IsNilDataVar := ⟨.select none⟩

private def IsNilDataVar.isListOpen : IsNilDataVar -> Bool
  | .select tok => decide (tok = some .listOpen)
  | _ => false

private def IsNilDataVar.isSome : IsNilDataVar -> Bool
  | .select tok => tok.isSome
  | _ => false

private def IsNilDataVar.isClose : IsNilDataVar -> Bool
  | .select tok => decide (tok = some .close)
  | _ => false

private def emptyVar : IsNilDataVar -> IsNilEmptyBody.Var
  | .empty var => var
  | _ => IsNilEmptyBody.initial

private def nonemptyVar : IsNilDataVar -> IsNilNonemptyBody.Var
  | .nonempty var => var
  | _ => IsNilNonemptyBody.initial

private def liftEmptyStmt :
    TM2.Stmt dataLayout.Γ IsNilEmptyBody.Label IsNilEmptyBody.Var ->
      TM2.Stmt dataLayout.Γ IsNilDataLabel IsNilDataVar
  | .push key value next =>
      .push key (fun var => value (emptyVar var)) (liftEmptyStmt next)
  | .peek key update next =>
      .peek key (fun var tok => .empty (update (emptyVar var) tok))
        (liftEmptyStmt next)
  | .pop key update next =>
      .pop key (fun var tok => .empty (update (emptyVar var) tok))
        (liftEmptyStmt next)
  | .load update next =>
      .load (fun var => .empty (update (emptyVar var))) (liftEmptyStmt next)
  | .branch test yes no =>
      .branch (fun var => test (emptyVar var))
        (liftEmptyStmt yes) (liftEmptyStmt no)
  | .goto next => .goto (fun var => .empty (next (emptyVar var)))
  | .halt => .load (fun _ => .select none) .halt

private def liftNonemptyStmt :
    TM2.Stmt dataLayout.Γ IsNilNonemptyBody.Label IsNilNonemptyBody.Var ->
      TM2.Stmt dataLayout.Γ IsNilDataLabel IsNilDataVar
  | .push key value next =>
      .push key (fun var => value (nonemptyVar var)) (liftNonemptyStmt next)
  | .peek key update next =>
      .peek key (fun var tok => .nonempty (update (nonemptyVar var) tok))
        (liftNonemptyStmt next)
  | .pop key update next =>
      .pop key (fun var tok => .nonempty (update (nonemptyVar var) tok))
        (liftNonemptyStmt next)
  | .load update next =>
      .load (fun var => .nonempty (update (nonemptyVar var)))
        (liftNonemptyStmt next)
  | .branch test yes no =>
      .branch (fun var => test (nonemptyVar var))
        (liftNonemptyStmt yes) (liftNonemptyStmt no)
  | .goto next => .goto (fun var => .nonempty (next (nonemptyVar var)))
  | .halt => .load (fun _ => .select none) .halt

/-- A finite, input-independent isNil microprogram.  Its first machine step
temporarily removes `listOpen`, inspects the second token, restores `listOpen`,
and selects one of two static `drop; pushLit` bodies. -/
def applyIsNilDataProg : Prog dataLayout where
  Label := IsNilDataLabel
  Var := IsNilDataVar
  main := .select
  initial := .select none
  code
    | .select => by
        let fail : TM2.Stmt dataLayout.Γ IsNilDataLabel IsNilDataVar :=
          .goto fun _ => IsNilDataLabel.fail
        let chooseEmpty : TM2.Stmt dataLayout.Γ IsNilDataLabel IsNilDataVar :=
          .load (fun _ => IsNilDataVar.empty IsNilEmptyBody.initial)
            (.goto fun _ => IsNilDataLabel.empty IsNilEmptyBody.main)
        let chooseNonempty : TM2.Stmt dataLayout.Γ IsNilDataLabel IsNilDataVar :=
          .load (fun _ => IsNilDataVar.nonempty IsNilNonemptyBody.initial)
            (.goto fun _ => IsNilDataLabel.nonempty IsNilNonemptyBody.main)
        let inspect : TM2.Stmt dataLayout.Γ IsNilDataLabel IsNilDataVar :=
          .branch IsNilDataVar.isSome
            (.branch IsNilDataVar.isClose chooseEmpty chooseNonempty) fail
        exact .peek DataKey.values (fun _ tok => IsNilDataVar.select tok)
          (.branch IsNilDataVar.isListOpen
            (.pop DataKey.values (fun var _ => var)
              (.peek DataKey.values (fun _ tok => IsNilDataVar.select tok)
                (.push DataKey.values (fun _ => VTok.listOpen) inspect)))
            fail)
    | .empty label => liftEmptyStmt (IsNilEmptyBody.code label)
    | .nonempty label => liftNonemptyStmt (IsNilNonemptyBody.code label)
    | .fail => .goto fun _ => .fail

private def embedEmptyCfg : (compile IsNilEmptyBody).Cfg ->
    (compile applyIsNilDataProg).Cfg
  | ⟨some label, var, s⟩ => ⟨some (.empty label), .empty var, s⟩
  | ⟨none, _, s⟩ => ⟨none, .select none, s⟩

private def embedNonemptyCfg : (compile IsNilNonemptyBody).Cfg ->
    (compile applyIsNilDataProg).Cfg
  | ⟨some label, var, s⟩ => ⟨some (.nonempty label), .nonempty var, s⟩
  | ⟨none, _, s⟩ => ⟨none, .select none, s⟩

private theorem stepAux_liftEmpty
    (stmt : TM2.Stmt dataLayout.Γ IsNilEmptyBody.Label IsNilEmptyBody.Var)
    (var : IsNilEmptyBody.Var) (s : Stacks dataLayout) :
    TM2.stepAux (liftEmptyStmt stmt) (.empty var) s =
      embedEmptyCfg (TM2.stepAux stmt var s) := by
  induction stmt generalizing var s with
  | push key value next ih =>
      simp only [liftEmptyStmt, emptyVar, Turing.TM2.stepAux]
      convert ih var (Function.update s key (value var :: s key)) using 1
      all_goals rfl
  | peek key update next ih =>
      simp only [liftEmptyStmt, emptyVar, Turing.TM2.stepAux]
      convert ih (update var (s key).head?) s using 1
      all_goals rfl
  | pop key update next ih =>
      simp only [liftEmptyStmt, emptyVar, Turing.TM2.stepAux]
      convert ih (update var (s key).head?)
        (Function.update s key (s key).tail) using 1
      all_goals rfl
  | load update next ih =>
      simpa [liftEmptyStmt, emptyVar, Turing.TM2.stepAux] using ih (update var) s
  | branch test yes no ihYes ihNo =>
      cases htest : test var <;>
        simp [liftEmptyStmt, emptyVar, Turing.TM2.stepAux, htest, ihYes, ihNo]
  | goto next => rfl
  | halt => rfl

private theorem stepAux_liftNonempty
    (stmt : TM2.Stmt dataLayout.Γ IsNilNonemptyBody.Label IsNilNonemptyBody.Var)
    (var : IsNilNonemptyBody.Var) (s : Stacks dataLayout) :
    TM2.stepAux (liftNonemptyStmt stmt) (.nonempty var) s =
      embedNonemptyCfg (TM2.stepAux stmt var s) := by
  induction stmt generalizing var s with
  | push key value next ih =>
      simp only [liftNonemptyStmt, nonemptyVar, Turing.TM2.stepAux]
      convert ih var (Function.update s key (value var :: s key)) using 1
      all_goals rfl
  | peek key update next ih =>
      simp only [liftNonemptyStmt, nonemptyVar, Turing.TM2.stepAux]
      convert ih (update var (s key).head?) s using 1
      all_goals rfl
  | pop key update next ih =>
      simp only [liftNonemptyStmt, nonemptyVar, Turing.TM2.stepAux]
      convert ih (update var (s key).head?)
        (Function.update s key (s key).tail) using 1
      all_goals rfl
  | load update next ih =>
      simpa [liftNonemptyStmt, nonemptyVar, Turing.TM2.stepAux] using
        ih (update var) s
  | branch test yes no ihYes ihNo =>
      cases htest : test var <;>
        simp [liftNonemptyStmt, nonemptyVar, Turing.TM2.stepAux, htest, ihYes, ihNo]
  | goto next => rfl
  | halt => rfl

private theorem empty_step {cfg out : (compile IsNilEmptyBody).Cfg}
    (step : (compile IsNilEmptyBody).step cfg = some out) :
    (compile applyIsNilDataProg).step (embedEmptyCfg cfg) =
      some (embedEmptyCfg out) := by
  rcases cfg with ⟨label, var, s⟩
  cases label with
  | none => simp [Turing.TM2.step] at step
  | some label =>
      simp only [compile_step, Turing.TM2.step, embedEmptyCfg, applyIsNilDataProg]
      have hout := Option.some.inj step
      subst out
      exact congrArg some (stepAux_liftEmpty (IsNilEmptyBody.code label) var s)

private theorem nonempty_step {cfg out : (compile IsNilNonemptyBody).Cfg}
    (step : (compile IsNilNonemptyBody).step cfg = some out) :
    (compile applyIsNilDataProg).step (embedNonemptyCfg cfg) =
      some (embedNonemptyCfg out) := by
  rcases cfg with ⟨label, var, s⟩
  cases label with
  | none => simp [Turing.TM2.step] at step
  | some label =>
      simp only [compile_step, Turing.TM2.step, embedNonemptyCfg, applyIsNilDataProg]
      have hout := Option.some.inj step
      subst out
      exact congrArg some
        (stepAux_liftNonempty (IsNilNonemptyBody.code label) var s)

private theorem cfgRun_embed_empty (time : Nat)
    (cfg out : (compile IsNilEmptyBody).Cfg)
    (run : cfgRun IsNilEmptyBody cfg time = some out) :
    cfgRun applyIsNilDataProg (embedEmptyCfg cfg) time =
      some (embedEmptyCfg out) := by
  induction time generalizing out with
  | zero =>
      have hout := Option.some.inj run
      subst out
      rfl
  | succ time ih =>
      rw [cfgRun_succ] at run ⊢
      cases hprefix : cfgRun IsNilEmptyBody cfg time with
      | none => simp [hprefix] at run
      | some middle =>
          rw [ih middle hprefix]
          apply empty_step
          simpa [hprefix] using run

private theorem cfgRun_embed_nonempty (time : Nat)
    (cfg out : (compile IsNilNonemptyBody).Cfg)
    (run : cfgRun IsNilNonemptyBody cfg time = some out) :
    cfgRun applyIsNilDataProg (embedNonemptyCfg cfg) time =
      some (embedNonemptyCfg out) := by
  induction time generalizing out with
  | zero =>
      have hout := Option.some.inj run
      subst out
      rfl
  | succ time ih =>
      rw [cfgRun_succ] at run ⊢
      cases hprefix : cfgRun IsNilNonemptyBody cfg time with
      | none => simp [hprefix] at run
      | some middle =>
          rw [ih middle hprefix]
          apply nonempty_step
          simpa [hprefix] using run

private theorem isNil_iterate_none {L : Layout} (Q : Prog L) (time : Nat) :
    (fun current => current.bind (compile Q).step)^[time] none = none := by
  induction time with
  | zero => rfl
  | succ time ih => rw [Function.iterate_succ_apply]; exact ih

private theorem cfgRun_succ_front {L : Layout} (Q : Prog L)
    (cfg : (compile Q).Cfg) (time : Nat) :
    cfgRun Q cfg (time + 1) =
      ((compile Q).step cfg).bind fun next => cfgRun Q next time := by
  rw [cfgRun, show time + 1 = time.succ by omega, Function.iterate_succ_apply]
  cases hstep : (compile Q).step cfg with
  | some next => simp only [Option.bind_some, hstep]; rfl
  | none =>
      simp only [Option.bind_some, hstep, Option.bind_none]
      exact isNil_iterate_none Q time

private theorem machineRun_succ_front {L : Layout} (Q : Prog L)
    (s : Stacks L) (time : Nat) :
    machineRun Q s (time + 1) =
      ((compile Q).step (startCfg Q s)).bind fun next => cfgRun Q next time := by
  change cfgRun Q (startCfg Q s) (time + 1) = _
  exact cfgRun_succ_front Q (startCfg Q s) time

private theorem select_empty_step (input output : List Bool) (env rest : List V) :
    (compile applyIsNilDataProg).step
      (startCfg applyIsNilDataProg
        (dataStacks input output env (.list [] :: rest) [] [] 0)) =
    some (embedEmptyCfg (startCfg IsNilEmptyBody
      (dataStacks input output env (.list [] :: rest) [] [] 0))) := by
  simp [compile, startCfg, applyIsNilDataProg, dataLayout, DataKey.Alphabet,
    IsNilDataVar.isListOpen,
    IsNilDataVar.isSome, IsNilDataVar.isClose, embedEmptyCfg, dataStacks,
    encodeValues_cons, encodeV, Turing.TM2.step, Turing.TM2.stepAux,
    IsNilEmptyBody]
  congr 3
  funext key
  cases key <;> simp [Function.update, dataStacks, encodeValues_cons, encodeV]

private theorem select_nonempty_step (x : V) (xs : List V)
    (input output : List Bool) (env rest : List V) :
    (compile applyIsNilDataProg).step
      (startCfg applyIsNilDataProg
        (dataStacks input output env (.list (x :: xs) :: rest) [] [] 0)) =
    some (embedNonemptyCfg (startCfg IsNilNonemptyBody
      (dataStacks input output env (.list (x :: xs) :: rest) [] [] 0))) := by
  cases x <;>
    simp [compile, startCfg, applyIsNilDataProg, dataLayout, DataKey.Alphabet,
      IsNilDataVar.isListOpen,
      IsNilDataVar.isSome, IsNilDataVar.isClose, embedNonemptyCfg, dataStacks,
      encodeValues_cons, encodeV, Turing.TM2.step, Turing.TM2.stepAux,
      IsNilNonemptyBody]
  all_goals
    congr 3
    funext key
    cases key <;> simp [Function.update, dataStacks, encodeValues_cons, encodeV]

private theorem body_run (xs rest : List V) (input output : List Bool)
    (env : List V) (result : Nat) :
    machineRun (dropTopValueProg.seq (pushLitProg (.nat result)))
      (dataStacks input output env (.list xs :: rest) [] [] 0)
      ((encodeV (.list xs)).length + ((encodeV (.nat result)).length + 1)) =
    some (haltCfg (dropTopValueProg.seq (pushLitProg (.nat result)))
      (dataStacks input output env (.nat result :: rest) [] [] 0)) := by
  exact machineRun_seq dropTopValueProg (pushLitProg (.nat result))
    (dataStacks input output env (.list xs :: rest) [] [] 0)
    (dataStacks input output env rest [] [] 0)
    (dataStacks input output env (.nat result :: rest) [] [] 0)
    (dropTopValue_run (.list xs) rest input output env)
    (pushLitProg_exec (.nat result) input output env rest).1

theorem applyIsNilDataProg_run (xs rest : List V)
    (input output : List Bool) (env : List V) :
    machineRun applyIsNilDataProg
      (dataStacks input output env (.list xs :: rest) [] [] 0)
      ((encodeV (.list xs)).length +
        (encodeV (.nat (if xs.isEmpty then 1 else 0))).length + 2) =
    some (haltCfg applyIsNilDataProg
      (dataStacks input output env
        (.nat (if xs.isEmpty then 1 else 0) :: rest) [] [] 0)) := by
  cases xs with
  | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      rw [show (encodeV (.list [])).length + (encodeV (.nat 1)).length + 2 =
        ((encodeV (.list [])).length + ((encodeV (.nat 1)).length + 1)) + 1 by omega,
        machineRun_succ_front, select_empty_step]
      convert cfgRun_embed_empty
          ((encodeV (.list [])).length + ((encodeV (.nat 1)).length + 1))
          (startCfg IsNilEmptyBody
            (dataStacks input output env (.list [] :: rest) [] [] 0))
          (haltCfg IsNilEmptyBody
            (dataStacks input output env (.nat 1 :: rest) [] [] 0))
          (body_run [] rest input output env 1) using 1 <;>
        simp [embedEmptyCfg, IsNilEmptyBody, haltCfg, applyIsNilDataProg]
  | cons x xs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [show (encodeV (.list (x :: xs))).length + (encodeV (.nat 0)).length + 2 =
        ((encodeV (.list (x :: xs))).length + ((encodeV (.nat 0)).length + 1)) + 1 by omega,
        machineRun_succ_front, select_nonempty_step]
      convert cfgRun_embed_nonempty
          ((encodeV (.list (x :: xs))).length + ((encodeV (.nat 0)).length + 1))
          (startCfg IsNilNonemptyBody
            (dataStacks input output env (.list (x :: xs) :: rest) [] [] 0))
          (haltCfg IsNilNonemptyBody
            (dataStacks input output env (.nat 0 :: rest) [] [] 0))
          (body_run (x :: xs) rest input output env 0) using 1 <;>
        simp [embedNonemptyCfg, IsNilNonemptyBody, haltCfg, applyIsNilDataProg]

private theorem isNilBody_exec (xs rest : List V) (input output : List Bool)
    (env : List V) (result : Nat) :
    Exec (dropTopValueProg.seq (pushLitProg (.nat result)))
      (dataStacks input output env (.list xs :: rest) [] [] 0)
      (dataStacks input output env (.nat result :: rest) [] [] 0)
      ((encodeV (.list xs)).length + ((encodeV (.nat result)).length + 1))
      (max
        (total dataLayout
          (dataStacks input output env (.list xs :: rest) [] [] 0))
        (total dataLayout (dataStacks input output env rest [] [] 0) +
          (encodeV (.nat result)).length)) := by
  exact (dropTopValue_exec (.list xs) rest input output env).seq
    (pushLitProg_exec (.nat result) input output env rest)

private theorem encodeV_nat_zero_le_five : (encodeV (.nat 0)).length ≤ 5 := by
  norm_num [BinaryBudget.width]

private theorem encodeV_nat_one_le_five : (encodeV (.nat 1)).length ≤ 5 := by
  norm_num [BinaryBudget.width]

private theorem isNilData_after_halt (xs rest : List V)
    (input output : List Bool) (env : List V) :
    machineRun applyIsNilDataProg
      (dataStacks input output env (.list xs :: rest) [] [] 0)
      ((encodeV (.list xs)).length +
        (encodeV (.nat (if xs.isEmpty then 1 else 0))).length + 3) = none := by
  rw [show (encodeV (.list xs)).length +
      (encodeV (.nat (if xs.isEmpty then 1 else 0))).length + 3 =
      ((encodeV (.list xs)).length +
        (encodeV (.nat (if xs.isEmpty then 1 else 0))).length + 2) + 1 by omega,
    machineRun_succ, applyIsNilDataProg_run]
  rfl

theorem applyIsNilDataProg_exec (xs rest : List V)
    (input output : List Bool) (env : List V) :
    Exec applyIsNilDataProg
      (dataStacks input output env (.list xs :: rest) [] [] 0)
      (dataStacks input output env
        (.nat (if xs.isEmpty then 1 else 0) :: rest) [] [] 0)
      ((encodeV (.list xs)).length +
        (encodeV (.nat (if xs.isEmpty then 1 else 0))).length + 2)
      (total dataLayout
        (dataStacks input output env (.list xs :: rest) [] [] 0) + 5) := by
  constructor
  · exact applyIsNilDataProg_run xs rest input output env
  · intro elapsed cfg hrun
    have helapsed : elapsed ≤ (encodeV (.list xs)).length +
        (encodeV (.nat (if xs.isEmpty then 1 else 0))).length + 2 := by
      by_contra hle
      have hlate : (encodeV (.list xs)).length +
          (encodeV (.nat (if xs.isEmpty then 1 else 0))).length + 3 ≤ elapsed := by
        omega
      have hnone := machineRun_none_of_le applyIsNilDataProg
        (dataStacks input output env (.list xs :: rest) [] [] 0)
        (isNilData_after_halt xs rest input output env) hlate
      rw [hrun] at hnone
      contradiction
    cases elapsed with
    | zero =>
        have hcfg := Option.some.inj hrun.symm
        subst cfg
        simp [startCfg]
    | succ elapsed =>
        cases xs with
        | nil =>
            have hbody := isNilBody_exec [] rest input output env 1
            have htime : elapsed ≤
                (encodeV (.list [])).length + ((encodeV (.nat 1)).length + 1) := by
              simp only [List.isEmpty_nil, ↓reduceIte] at helapsed
              omega
            rw [machineRun_succ_front, select_empty_step] at hrun
            cases hlocal : cfgRun IsNilEmptyBody
                (startCfg IsNilEmptyBody
                  (dataStacks input output env (.list [] :: rest) [] [] 0)) elapsed with
            | none =>
                have hnone := machineRun_none_of_le IsNilEmptyBody
                  (dataStacks input output env (.list [] :: rest) [] [] 0)
                  hlocal htime
                rw [hbody.1] at hnone
                contradiction
            | some localCfg =>
                have hwhole := cfgRun_embed_empty elapsed
                  (startCfg IsNilEmptyBody
                    (dataStacks input output env (.list [] :: rest) [] [] 0))
                  localCfg hlocal
                have hcfg : cfg = embedEmptyCfg localCfg :=
                  Option.some.inj (hwhole.symm.trans hrun).symm
                subst cfg
                have hb := hbody.2 elapsed localCfg hlocal
                have htail :
                    total dataLayout (dataStacks input output env rest [] [] 0) ≤
                      total dataLayout
                        (dataStacks input output env (.list [] :: rest) [] [] 0) := by
                  simp [dataStacks_total, encodedValuesSize, encodeV]
                have hnat := encodeV_nat_one_le_five
                have hpeak : max
                    (total dataLayout
                      (dataStacks input output env (.list [] :: rest) [] [] 0))
                    (total dataLayout (dataStacks input output env rest [] [] 0) +
                      (encodeV (.nat 1)).length) ≤
                    total dataLayout
                      (dataStacks input output env (.list [] :: rest) [] [] 0) + 5 := by
                  apply max_le
                  · omega
                  · omega
                rcases localCfg with ⟨label, var, s⟩
                cases label <;> simp [embedEmptyCfg]
                all_goals
                  simpa only [dataStacks_total] using hb.trans hpeak
        | cons x xs =>
            have hbody := isNilBody_exec (x :: xs) rest input output env 0
            have htime : elapsed ≤
                (encodeV (.list (x :: xs))).length +
                  ((encodeV (.nat 0)).length + 1) := by
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at helapsed
              omega
            rw [machineRun_succ_front, select_nonempty_step] at hrun
            cases hlocal : cfgRun IsNilNonemptyBody
                (startCfg IsNilNonemptyBody
                  (dataStacks input output env (.list (x :: xs) :: rest) [] [] 0)) elapsed with
            | none =>
                have hnone := machineRun_none_of_le IsNilNonemptyBody
                  (dataStacks input output env (.list (x :: xs) :: rest) [] [] 0)
                  hlocal htime
                rw [hbody.1] at hnone
                contradiction
            | some localCfg =>
                have hwhole := cfgRun_embed_nonempty elapsed
                  (startCfg IsNilNonemptyBody
                    (dataStacks input output env (.list (x :: xs) :: rest) [] [] 0))
                  localCfg hlocal
                have hcfg : cfg = embedNonemptyCfg localCfg :=
                  Option.some.inj (hwhole.symm.trans hrun).symm
                subst cfg
                have hb := hbody.2 elapsed localCfg hlocal
                have htail :
                    total dataLayout (dataStacks input output env rest [] [] 0) ≤
                      total dataLayout
                        (dataStacks input output env (.list (x :: xs) :: rest) [] [] 0) := by
                  simp [dataStacks_total, encodedValuesSize, encodeV]
                have hnat := encodeV_nat_zero_le_five
                have hpeak : max
                    (total dataLayout
                      (dataStacks input output env (.list (x :: xs) :: rest) [] [] 0))
                    (total dataLayout (dataStacks input output env rest [] [] 0) +
                      (encodeV (.nat 0)).length) ≤
                    total dataLayout
                      (dataStacks input output env (.list (x :: xs) :: rest) [] [] 0) + 5 := by
                  apply max_le
                  · omega
                  · omega
                rcases localCfg with ⟨label, var, s⟩
                cases label <;> simp [embedNonemptyCfg]
                all_goals
                  simpa only [dataStacks_total] using hb.trans hpeak

def applyIsNilMicroProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (_pc : PC P) : Prog (vmLayout P) :=
  liftDataProg P applyIsNilDataProg

abbrev ApplyIsNilMicroLabel {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) := Σ pc : PC P, (applyIsNilMicroProg P pc).Label

abbrev ApplyIsNilWholeLabel {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) := PC P ⊕ (ApplyIsNilMicroLabel P ⊕ Unit)

abbrev ApplyIsNilMicroVar {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) := Σ pc : PC P, (applyIsNilMicroProg P pc).Var

abbrev ApplyIsNilWholeVar {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) := Unit ⊕ ApplyIsNilMicroVar P

instance {F : Type} [Fintype F] [DecidableEq F] (P : Program F) :
    Inhabited (ApplyIsNilWholeVar P) := ⟨.inl ()⟩

private def isNilDispatchLabel {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (pc : PC P) : ApplyIsNilWholeLabel P := .inl pc

private def isNilMicroLabel {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (micro : ApplyIsNilMicroLabel P) : ApplyIsNilWholeLabel P :=
  .inr (.inl micro)

private def isNilFailLabel {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} : ApplyIsNilWholeLabel P := .inr (.inr ())

private def isNilLocalVar {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) : ApplyIsNilWholeVar P ->
      (applyIsNilMicroProg P pc).Var
  | .inl _ => (applyIsNilMicroProg P pc).initial
  | .inr ⟨_, var⟩ => var

private def liftIsNilMicroStmt {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) :
    TM2.Stmt (vmLayout P).Γ (applyIsNilMicroProg P pc).Label
        (applyIsNilMicroProg P pc).Var ->
      TM2.Stmt (vmLayout P).Γ (ApplyIsNilWholeLabel P) (ApplyIsNilWholeVar P)
  | .push key value next =>
      .push key (fun var => value (isNilLocalVar P pc var))
        (liftIsNilMicroStmt P pc next)
  | .peek key update next =>
      .peek key (fun var tok => .inr ⟨pc, update (isNilLocalVar P pc var) tok⟩)
        (liftIsNilMicroStmt P pc next)
  | .pop key update next =>
      .pop key (fun var tok => .inr ⟨pc, update (isNilLocalVar P pc var) tok⟩)
        (liftIsNilMicroStmt P pc next)
  | .load update next =>
      .load (fun var => .inr ⟨pc, update (isNilLocalVar P pc var)⟩)
        (liftIsNilMicroStmt P pc next)
  | .branch test yes no =>
      .branch (fun var => test (isNilLocalVar P pc var))
        (liftIsNilMicroStmt P pc yes) (liftIsNilMicroStmt P pc no)
  | .goto next => .goto (fun var => isNilMicroLabel ⟨pc, next (isNilLocalVar P pc var)⟩)
  | .halt => .load (fun _ => .inl ()) .halt

/-- Fixed-program all-PC dispatcher supporting exactly `.apply .isNil 1`. -/
def applyIsNilWholeDispatcher {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := ApplyIsNilWholeLabel P
  Var := ApplyIsNilWholeVar P
  main := isNilDispatchLabel (entryPC P P.main)
  initial := .inl ()
  code
    | .inl pc =>
        match fetch P pc with
        | .apply .isNil 1 =>
            .load (fun _ => .inr ⟨pc, (applyIsNilMicroProg P pc).initial⟩)
              (.goto fun _ => isNilMicroLabel ⟨pc, (applyIsNilMicroProg P pc).main⟩)
        | _ => .goto fun _ => isNilFailLabel
    | .inr (.inl ⟨pc, label⟩) =>
        match fetch P pc with
        | .apply .isNil 1 =>
            match advance pc 1 with
            | some next => redirectHalt
                (fun label => label) (isNilDispatchLabel next)
                (liftIsNilMicroStmt P pc ((applyIsNilMicroProg P pc).code label))
            | none => redirectHalt
                (fun label => label) isNilFailLabel
                (liftIsNilMicroStmt P pc ((applyIsNilMicroProg P pc).code label))
        | _ => .goto fun _ => isNilFailLabel
    | .inr (.inr _) => .goto fun _ => isNilFailLabel

def applyIsNilWholeCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (current : PC P) (input output : List Bool)
    (env values : List V) (frames : List (Frame P)) :
    (compile (applyIsNilWholeDispatcher P)).Cfg where
  l := some (isNilDispatchLabel current)
  var := .inl ()
  stk := vmBoundaryStacks P input output env values frames

private def embedIsNilCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) :
    (compile (applyIsNilMicroProg P pc)).Cfg ->
      (compile (applyIsNilWholeDispatcher P)).Cfg
  | ⟨some label, var, s⟩ =>
      ⟨some (isNilMicroLabel ⟨pc, label⟩), .inr ⟨pc, var⟩, s⟩
  | ⟨none, _, s⟩ => ⟨some (isNilDispatchLabel next), .inl (), s⟩

private theorem isNil_stepAux_redirect {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc : PC P) (exit : ApplyIsNilWholeLabel P)
    (stmt : TM2.Stmt (vmLayout P).Γ (applyIsNilMicroProg P pc).Label
      (applyIsNilMicroProg P pc).Var)
    (var : (applyIsNilMicroProg P pc).Var) (s : Stacks (vmLayout P)) :
    TM2.stepAux
      (redirectHalt (fun label => label) exit (liftIsNilMicroStmt P pc stmt))
      (.inr ⟨pc, var⟩) s =
      match TM2.stepAux stmt var s with
      | ⟨some label, nextVar, nextStk⟩ =>
          ⟨some (isNilMicroLabel ⟨pc, label⟩), .inr ⟨pc, nextVar⟩, nextStk⟩
      | ⟨none, _, nextStk⟩ => ⟨some exit, .inl (), nextStk⟩ := by
  induction stmt generalizing var s with
  | push key value next ih =>
      simpa [redirectHalt, liftIsNilMicroStmt, isNilLocalVar,
        Turing.TM2.stepAux] using
        ih var (Function.update s key (value var :: s key))
  | peek key update next ih =>
      simpa [redirectHalt, liftIsNilMicroStmt, isNilLocalVar,
        Turing.TM2.stepAux] using ih (update var (s key).head?) s
  | pop key update next ih =>
      simpa [redirectHalt, liftIsNilMicroStmt, isNilLocalVar,
        Turing.TM2.stepAux] using
        ih (update var (s key).head?) (Function.update s key (s key).tail)
  | load update next ih =>
      simpa [redirectHalt, liftIsNilMicroStmt, isNilLocalVar,
        Turing.TM2.stepAux] using ih (update var) s
  | branch test yes no ihYes ihNo =>
      cases htest : test var <;>
        simp [redirectHalt, liftIsNilMicroStmt, isNilLocalVar,
          Turing.TM2.stepAux, htest, ihYes, ihNo]
  | goto next => rfl
  | halt => rfl

private theorem isNil_micro_step {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P)
    (hfetch : fetch P pc = .apply .isNil 1)
    (hnext : advance pc 1 = some next)
    {cfg out : (compile (applyIsNilMicroProg P pc)).Cfg}
    (hstep : (compile (applyIsNilMicroProg P pc)).step cfg = some out) :
    (compile (applyIsNilWholeDispatcher P)).step (embedIsNilCfg P pc next cfg) =
      some (embedIsNilCfg P pc next out) := by
  rcases cfg with ⟨label, var, s⟩
  cases label with
  | none => simp [Turing.TM2.step] at hstep
  | some label =>
      simp only [compile_step, Turing.TM2.step, embedIsNilCfg]
      have hout := Option.some.inj hstep
      subst out
      simp only [isNilMicroLabel, applyIsNilWholeDispatcher, hfetch, hnext]
      change some (TM2.stepAux
        (redirectHalt (fun label => label) (isNilDispatchLabel next)
          (liftIsNilMicroStmt P pc ((applyIsNilMicroProg P pc).code label)))
          (.inr ⟨pc, var⟩) s) = _
      change some (TM2.stepAux
        (redirectHalt (fun label => label) (isNilDispatchLabel next)
          (liftIsNilMicroStmt P pc ((applyIsNilMicroProg P pc).code label)))
          (.inr ⟨pc, var⟩) s) =
        some (match TM2.stepAux ((applyIsNilMicroProg P pc).code label) var s with
          | ⟨some nextLabel, nextVar, nextStk⟩ =>
              ⟨some (isNilMicroLabel ⟨pc, nextLabel⟩),
                .inr ⟨pc, nextVar⟩, nextStk⟩
          | ⟨none, _, nextStk⟩ =>
              ⟨some (isNilDispatchLabel next), .inl (), nextStk⟩)
      rw [isNil_stepAux_redirect P pc (isNilDispatchLabel next)]

private theorem isNil_micro_cfgRun {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P)
    (hfetch : fetch P pc = .apply .isNil 1)
    (hnext : advance pc 1 = some next) (time : Nat)
    (cfg out : (compile (applyIsNilMicroProg P pc)).Cfg)
    (run : cfgRun (applyIsNilMicroProg P pc) cfg time = some out) :
    cfgRun (applyIsNilWholeDispatcher P) (embedIsNilCfg P pc next cfg) time =
      some (embedIsNilCfg P pc next out) := by
  induction time generalizing out with
  | zero =>
      have mapped := congrArg (Option.map (embedIsNilCfg P pc next)) run
      simpa [cfgRun] using mapped
  | succ time ih =>
      rw [cfgRun_succ] at run ⊢
      cases hprefix : cfgRun (applyIsNilMicroProg P pc) cfg time with
      | none => simp [hprefix] at run
      | some middle =>
          rw [ih middle hprefix]
          apply isNil_micro_step P pc next hfetch hnext
          simpa [hprefix] using run

private theorem isNil_dispatch_step {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P)
    (hfetch : fetch P pc = .apply .isNil 1)
    (input output : List Bool) (env values : List V) (frames : List (Frame P)) :
    (compile (applyIsNilWholeDispatcher P)).step
        (applyIsNilWholeCfg P pc input output env values frames) =
      some (embedIsNilCfg P pc next
        (startCfg (applyIsNilMicroProg P pc)
          (vmBoundaryStacks P input output env values frames))) := by
  simp only [compile_step, Turing.TM2.step, applyIsNilWholeCfg]
  have hcode : (applyIsNilWholeDispatcher P).code (isNilDispatchLabel pc) =
      TM2.Stmt.load
        (fun _ => .inr ⟨pc, (applyIsNilMicroProg P pc).initial⟩)
        (TM2.Stmt.goto (fun _ =>
          isNilMicroLabel ⟨pc, (applyIsNilMicroProg P pc).main⟩)) := by
    simp [applyIsNilWholeDispatcher, isNilDispatchLabel, hfetch]
  rw [hcode]
  rfl

private theorem isNil_embed_boundary {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List V)
    (frames : List (Frame P)) :
    embedDataStacks P (dataStacks input output env values [] [] 0)
        (encodeFrames P frames) =
      vmBoundaryStacks P input output env values frames := by
  funext key
  cases key <;>
    simp [embedDataStacks, dataStacks, vmBoundaryStacks, vmStacks, encodeValues]
  all_goals rfl

theorem applyIsNilWholeDispatcher_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (xs rest : List V)
    (input output : List Bool) (env : List V) (frames : List (Frame P))
    (hfetch : fetch P pc = .apply .isNil 1)
    (hnext : advance pc 1 = some next) :
    cfgRun (applyIsNilWholeDispatcher P)
      (applyIsNilWholeCfg P pc input output env (.list xs :: rest) frames)
      ((encodeV (.list xs)).length +
        (encodeV (.nat (if xs.isEmpty then 1 else 0))).length + 3) =
    some (applyIsNilWholeCfg P next input output env
      (.nat (if xs.isEmpty then 1 else 0) :: rest) frames) := by
  let result := if xs.isEmpty then 1 else 0
  have dataRun := applyIsNilDataProg_run xs rest input output env
  have liftedRun : machineRun (applyIsNilMicroProg P pc)
      (vmBoundaryStacks P input output env (.list xs :: rest) frames)
      ((encodeV (.list xs)).length + (encodeV (.nat result)).length + 2) =
    some (haltCfg (applyIsNilMicroProg P pc)
      (vmBoundaryStacks P input output env (.nat result :: rest) frames)) := by
    rw [show applyIsNilMicroProg P pc = liftDataProg P applyIsNilDataProg by rfl,
      ← isNil_embed_boundary P input output env (.list xs :: rest) frames,
      ← isNil_embed_boundary P input output env (.nat result :: rest) frames,
      machineRun_liftDataProg]
    rw [show machineRun applyIsNilDataProg
      (dataStacks input output env (.list xs :: rest) [] [] 0)
      ((encodeV (.list xs)).length + (encodeV (.nat result)).length + 2) =
      some (haltCfg applyIsNilDataProg
        (dataStacks input output env (.nat result :: rest) [] [] 0)) by
          simpa [result] using dataRun]
    change some (haltCfg (liftDataProg P applyIsNilDataProg)
      (embedDataStacks P
        (dataStacks input output env (.nat result :: rest) [] [] 0)
        (encodeFrames P frames))) =
      some (haltCfg (liftDataProg P applyIsNilDataProg)
        (vmBoundaryStacks P input output env (.nat result :: rest) frames))
    rw [isNil_embed_boundary]
  have microRun := isNil_micro_cfgRun P pc next hfetch hnext
    ((encodeV (.list xs)).length + (encodeV (.nat result)).length + 2)
    (startCfg (applyIsNilMicroProg P pc)
      (vmBoundaryStacks P input output env (.list xs :: rest) frames))
    (haltCfg (applyIsNilMicroProg P pc)
      (vmBoundaryStacks P input output env (.nat result :: rest) frames))
    liftedRun
  rw [show (encodeV (.list xs)).length +
      (encodeV (.nat (if xs.isEmpty then 1 else 0))).length + 3 =
      ((encodeV (.list xs)).length + (encodeV (.nat result)).length + 2) + 1 by
        simp [result],
    cfgRun_succ_front,
    isNil_dispatch_step P pc next hfetch input output env (.list xs :: rest) frames]
  simpa [embedIsNilCfg, applyIsNilWholeCfg, result, applyIsNilMicroProg,
    liftDataProg, haltCfg] using microRun

/-- Conservative live-space bound for the complete dispatch plus isNil macro. -/
theorem applyIsNilWholeDispatcher_space {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (xs rest : List V)
    (input output : List Bool) (env : List V) (frames : List (Frame P))
    (hfetch : fetch P pc = .apply .isNil 1)
    (hnext : advance pc 1 = some next)
    (elapsed : Nat) (cfg : (compile (applyIsNilWholeDispatcher P)).Cfg)
    (htime : elapsed ≤ (encodeV (.list xs)).length +
      (encodeV (.nat (if xs.isEmpty then 1 else 0))).length + 3)
    (hrun : cfgRun (applyIsNilWholeDispatcher P)
      (applyIsNilWholeCfg P pc input output env (.list xs :: rest) frames)
      elapsed = some cfg) :
    total (vmLayout P) cfg.stk ≤
      total (vmLayout P)
        (vmBoundaryStacks P input output env (.list xs :: rest) frames) + 5 := by
  let initial := vmBoundaryStacks P input output env (.list xs :: rest) frames
  let final := vmBoundaryStacks P input output env
    (.nat (if xs.isEmpty then 1 else 0) :: rest) frames
  have dataExec := applyIsNilDataProg_exec xs rest input output env
  have liftedExec := liftDataProg_exec P dataExec (frames := encodeFrames P frames)
  rw [isNil_embed_boundary P input output env (.list xs :: rest) frames,
    isNil_embed_boundary P input output env
      (.nat (if xs.isEmpty then 1 else 0) :: rest) frames] at liftedExec
  have hspace :
      total dataLayout
          (dataStacks input output env (.list xs :: rest) [] [] 0) + 5 +
          (encodeFrames P frames).length =
        total (vmLayout P) initial + 5 := by
    rw [vmBoundaryStacks_total_eq_data, encodeFrames_length]
    omega
  rw [hspace] at liftedExec
  have localExec : Exec (applyIsNilMicroProg P pc) initial final
      ((encodeV (.list xs)).length +
        (encodeV (.nat (if xs.isEmpty then 1 else 0))).length + 2)
      (total (vmLayout P) initial + 5) := by
    change Exec (applyIsNilMicroProg P pc)
      (vmBoundaryStacks P input output env (.list xs :: rest) frames)
      (vmBoundaryStacks P input output env
        (.nat (if xs.isEmpty then 1 else 0) :: rest) frames)
      ((encodeV (.list xs)).length +
        (encodeV (.nat (if xs.isEmpty then 1 else 0))).length + 2)
      (total (vmLayout P) initial + 5)
    simpa [applyIsNilMicroProg] using liftedExec
  cases elapsed with
  | zero =>
      have hcfg : cfg = applyIsNilWholeCfg P pc input output env
          (.list xs :: rest) frames := Option.some.inj hrun.symm
      subst cfg
      simp [applyIsNilWholeCfg]
  | succ elapsed =>
      have helapsed : elapsed ≤ (encodeV (.list xs)).length +
          (encodeV (.nat (if xs.isEmpty then 1 else 0))).length + 2 := by
        omega
      rw [cfgRun_succ_front,
        isNil_dispatch_step P pc next hfetch input output env
          (.list xs :: rest) frames] at hrun
      cases hlocal : cfgRun (applyIsNilMicroProg P pc)
          (startCfg (applyIsNilMicroProg P pc) initial) elapsed with
      | none =>
          have hnone : machineRun (applyIsNilMicroProg P pc) initial elapsed = none :=
            hlocal
          have hlate := machineRun_none_of_le (applyIsNilMicroProg P pc) initial
            hnone helapsed
          rw [localExec.1] at hlate
          contradiction
      | some localCfg =>
          have hwhole := isNil_micro_cfgRun P pc next hfetch hnext elapsed
            (startCfg (applyIsNilMicroProg P pc) initial) localCfg hlocal
          have hcfg : cfg = embedIsNilCfg P pc next localCfg := by
            exact Option.some.inj (hwhole.symm.trans hrun).symm
          subst cfg
          have hbound := localExec.2 elapsed localCfg hlocal
          rcases localCfg with ⟨label, var, s⟩
          cases label <;> exact hbound

end RegisterAutomata.PSpace.Lang.Runtime
