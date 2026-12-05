import RegisterAutomata.PSpace.Lang.Runtime.VMLayoutLift
import RegisterAutomata.PSpace.Lang.Runtime.VMDataRefinement

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

inductive SwapTopValuesLabel
  | beginA | scanA | beginB | scanB | emitA | emitB | fail
  deriving Fintype, DecidableEq

structure SwapTopValuesVar where
  tok : Option VTok
  nonempty : Bool
  deriving Fintype, DecidableEq, Inhabited

def swapTopTwoValuesInit : SwapTopValuesVar := ⟨none, false⟩

private def SwapTopValuesVar.isOpen : SwapTopValuesVar → Bool
  | ⟨some .natOpen, _⟩ | ⟨some .listOpen, _⟩ => true
  | _ => false

private def SwapTopValuesVar.isClose : SwapTopValuesVar → Bool
  | ⟨some .close, _⟩ => true
  | _ => false

private def swapFail : TM2.Stmt dataLayout.Γ SwapTopValuesLabel SwapTopValuesVar :=
  .load (fun _ => swapTopTwoValuesInit) (.goto fun _ => .fail)

private def swapBeginA : TM2.Stmt dataLayout.Γ SwapTopValuesLabel SwapTopValuesVar :=
  .peek .values (fun _ tok => ⟨tok, false⟩)
    (.branch (fun var => var.tok.isSome)
      (.branch SwapTopValuesVar.isOpen
        (.pop .values (fun var _ => var)
          (.push .restore (fun var => var.tok.getD .close)
            (.push .depth (fun _ => ())
              (.load (fun _ => swapTopTwoValuesInit) (.goto fun _ => .scanA)))))
        swapFail)
      swapFail)

private def swapBeginB : TM2.Stmt dataLayout.Γ SwapTopValuesLabel SwapTopValuesVar :=
  .peek .values (fun _ tok => ⟨tok, false⟩)
    (.branch (fun var => var.tok.isSome)
      (.branch SwapTopValuesVar.isOpen
        (.pop .values (fun var _ => var)
          (.push .copy (fun var => var.tok.getD .close)
            (.push .depth (fun _ => ())
              (.load (fun _ => swapTopTwoValuesInit) (.goto fun _ => .scanB)))))
        swapFail)
      swapFail)

private def swapScanA : TM2.Stmt dataLayout.Γ SwapTopValuesLabel SwapTopValuesVar := by
  let again : TM2.Stmt dataLayout.Γ SwapTopValuesLabel SwapTopValuesVar :=
    .load (fun _ => swapTopTwoValuesInit) (.goto fun _ => .scanA)
  let finish : TM2.Stmt dataLayout.Γ SwapTopValuesLabel SwapTopValuesVar :=
    .load (fun _ => swapTopTwoValuesInit) (.goto fun _ => .beginB)
  let close : TM2.Stmt dataLayout.Γ SwapTopValuesLabel SwapTopValuesVar :=
    .pop .depth (fun var _ => var)
      (.peek .depth (fun var top => ⟨var.tok, top.isSome⟩)
        (.branch (fun var => var.nonempty) again finish))
  let after : TM2.Stmt dataLayout.Γ SwapTopValuesLabel SwapTopValuesVar :=
    .branch SwapTopValuesVar.isOpen
      (.push .depth (fun _ => ()) again)
      (.branch SwapTopValuesVar.isClose close again)
  exact .peek .values (fun _ tok => ⟨tok, false⟩)
    (.branch (fun var => var.tok.isSome)
      (.pop .values (fun var _ => var)
        (.push .restore (fun var => var.tok.getD .close) after))
      swapFail)

private def swapScanB : TM2.Stmt dataLayout.Γ SwapTopValuesLabel SwapTopValuesVar := by
  let again : TM2.Stmt dataLayout.Γ SwapTopValuesLabel SwapTopValuesVar :=
    .load (fun _ => swapTopTwoValuesInit) (.goto fun _ => .scanB)
  let finish : TM2.Stmt dataLayout.Γ SwapTopValuesLabel SwapTopValuesVar :=
    .load (fun _ => swapTopTwoValuesInit) (.goto fun _ => .emitA)
  let close : TM2.Stmt dataLayout.Γ SwapTopValuesLabel SwapTopValuesVar :=
    .pop .depth (fun var _ => var)
      (.peek .depth (fun var top => ⟨var.tok, top.isSome⟩)
        (.branch (fun var => var.nonempty) again finish))
  let after : TM2.Stmt dataLayout.Γ SwapTopValuesLabel SwapTopValuesVar :=
    .branch SwapTopValuesVar.isOpen
      (.push .depth (fun _ => ()) again)
      (.branch SwapTopValuesVar.isClose close again)
  exact .peek .values (fun _ tok => ⟨tok, false⟩)
    (.branch (fun var => var.tok.isSome)
      (.pop .values (fun var _ => var)
        (.push .copy (fun var => var.tok.getD .close) after))
      swapFail)

private def swapEmitA : TM2.Stmt dataLayout.Γ SwapTopValuesLabel SwapTopValuesVar :=
  .peek .restore (fun _ tok => ⟨tok, false⟩)
    (.branch (fun var => var.tok.isSome)
      (.pop .restore (fun var _ => var)
        (.push .values (fun var => var.tok.getD .close)
          (.load (fun _ => swapTopTwoValuesInit)
            (.goto fun _ => .emitA))))
      (.load (fun _ => swapTopTwoValuesInit)
        (.goto fun _ => .emitB)))

private def swapEmitB : TM2.Stmt dataLayout.Γ SwapTopValuesLabel SwapTopValuesVar :=
  .peek .copy (fun _ tok => ⟨tok, false⟩)
    (.branch (fun var => var.tok.isSome)
      (.pop .copy (fun var _ => var)
        (.push .values (fun var => var.tok.getD .close)
          (.load (fun _ => swapTopTwoValuesInit)
            (.goto fun _ => .emitB))))
      (.load (fun _ => swapTopTwoValuesInit) .halt))

/-- A finite token machine which swaps the first two encoded values. -/
def swapTopTwoValuesDataProg : Prog dataLayout where
  Label := SwapTopValuesLabel
  Var := SwapTopValuesVar
  main := .beginA
  initial := swapTopTwoValuesInit
  code
    | .beginA => swapBeginA
    | .scanA => swapScanA
    | .beginB => swapBeginB
    | .scanB => swapScanB
    | .emitA => swapEmitA
    | .emitB => swapEmitB
    | .fail => swapFail

def swapTopTwoValuesStacks (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit) : Stacks dataLayout
  | .input => input
  | .output => output
  | .env => env
  | .values => values
  | .restore => restore
  | .copy => copy
  | .depth => depth

abbrev SwapTopValuesDataCfg := (compile swapTopTwoValuesDataProg).Cfg

private def swapDataCfg (label : Option SwapTopValuesLabel)
    (input output : List Bool) (env values restore copy : List VTok)
    (depth : List Unit) : SwapTopValuesDataCfg where
  l := label
  var := swapTopTwoValuesInit
  stk := swapTopTwoValuesStacks input output env values restore copy depth

private def swapDataRunFrom (cfg : SwapTopValuesDataCfg) (time : Nat) :
    Option SwapTopValuesDataCfg :=
  (fun current => current.bind (compile swapTopTwoValuesDataProg).step)^[time]
    (some cfg)

private theorem run_one {a b : SwapTopValuesDataCfg}
    (h : (compile swapTopTwoValuesDataProg).step a = some b) :
    swapDataRunFrom a 1 = some b := by
  simpa [swapDataRunFrom] using h

private theorem run_add {a b c : SwapTopValuesDataCfg} {m n : Nat}
    (h₁ : swapDataRunFrom a m = some b)
    (h₂ : swapDataRunFrom b n = some c) :
    swapDataRunFrom a (m + n) = some c := by
  rw [swapDataRunFrom, Nat.add_comm, Function.iterate_add_apply]
  rw [show (fun current => current.bind (compile swapTopTwoValuesDataProg).step)^[m]
      (some a) = some b by simpa [swapDataRunFrom] using h₁]
  simpa [swapDataRunFrom] using h₂

private theorem step_begin (side : Bool) (tok : VTok)
    (htok : tok = .natOpen ∨ tok = .listOpen)
    (input output : List Bool) (env values restore copy : List VTok) :
    (compile swapTopTwoValuesDataProg).step
      (swapDataCfg (some (if side then .beginA else .beginB)) input output env
        (tok :: values) restore copy []) =
    some (swapDataCfg (some (if side then .scanA else .scanB)) input output env values
      (if side then tok :: restore else restore)
      (if side then copy else tok :: copy) [()]) := by
  rcases htok with rfl | rfl <;> cases side <;>
    simp [swapTopTwoValuesDataProg, swapBeginA, swapBeginB, swapDataCfg,
      swapTopTwoValuesStacks,
      swapTopTwoValuesInit, SwapTopValuesVar.isOpen, swapFail, compile, dataLayout,
      DataKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext key <;> cases key <;> rfl

private theorem step_open (side : Bool) (tok : VTok)
    (htok : tok = .natOpen ∨ tok = .listOpen)
    (input output : List Bool) (env values restore copy : List VTok)
    (depth : List Unit) :
    (compile swapTopTwoValuesDataProg).step
      (swapDataCfg (some (if side then .scanA else .scanB)) input output env
        (tok :: values) restore copy (() :: depth)) =
    some (swapDataCfg (some (if side then .scanA else .scanB)) input output env values
      (if side then tok :: restore else restore)
      (if side then copy else tok :: copy) (() :: () :: depth)) := by
  rcases htok with rfl | rfl <;> cases side <;>
    simp [swapTopTwoValuesDataProg, swapScanA, swapScanB, swapDataCfg,
      swapTopTwoValuesStacks,
      swapTopTwoValuesInit, SwapTopValuesVar.isOpen, SwapTopValuesVar.isClose,
      swapFail, compile, dataLayout, DataKey.Alphabet, Turing.TM2.step,
      Turing.TM2.stepAux] <;> congr 3 <;> funext key <;> cases key <;> rfl

private theorem step_bit (side : Bool) (bit : Bool) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit) :
    (compile swapTopTwoValuesDataProg).step
      (swapDataCfg (some (if side then .scanA else .scanB)) input output env
        (.bit bit :: values) restore copy (() :: depth)) =
    some (swapDataCfg (some (if side then .scanA else .scanB)) input output env values
      (if side then .bit bit :: restore else restore)
      (if side then copy else .bit bit :: copy) (() :: depth)) := by
  cases side <;>
    simp [swapTopTwoValuesDataProg, swapScanA, swapScanB, swapDataCfg,
      swapTopTwoValuesStacks,
      swapTopTwoValuesInit, SwapTopValuesVar.isOpen, SwapTopValuesVar.isClose,
      swapFail, compile, dataLayout, DataKey.Alphabet, Turing.TM2.step,
      Turing.TM2.stepAux] <;> congr 3 <;> funext key <;> cases key <;> rfl

private theorem step_close_nested (side : Bool) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit) :
    (compile swapTopTwoValuesDataProg).step
      (swapDataCfg (some (if side then .scanA else .scanB)) input output env
        (.close :: values) restore copy (() :: () :: depth)) =
    some (swapDataCfg (some (if side then .scanA else .scanB)) input output env values
      (if side then .close :: restore else restore)
      (if side then copy else .close :: copy) (() :: depth)) := by
  cases side <;>
    simp [swapTopTwoValuesDataProg, swapScanA, swapScanB, swapDataCfg,
      swapTopTwoValuesStacks,
      swapTopTwoValuesInit, SwapTopValuesVar.isOpen, SwapTopValuesVar.isClose,
      swapFail, compile, dataLayout, DataKey.Alphabet, Turing.TM2.step,
      Turing.TM2.stepAux] <;> congr 3 <;> funext key <;> cases key <;> rfl

private theorem step_close_root (side : Bool) (input output : List Bool)
    (env values restore copy : List VTok) :
    (compile swapTopTwoValuesDataProg).step
      (swapDataCfg (some (if side then .scanA else .scanB)) input output env
        (.close :: values) restore copy [()]) =
    some (swapDataCfg (some (if side then .beginB else .emitA)) input output env values
      (if side then .close :: restore else restore)
      (if side then copy else .close :: copy) []) := by
  cases side <;>
    simp [swapTopTwoValuesDataProg, swapScanA, swapScanB, swapDataCfg,
      swapTopTwoValuesStacks,
      swapTopTwoValuesInit, SwapTopValuesVar.isOpen, SwapTopValuesVar.isClose,
      swapFail, compile, dataLayout, DataKey.Alphabet, Turing.TM2.step,
      Turing.TM2.stepAux] <;> congr 3 <;> funext key <;> cases key <;> rfl

private theorem scanBitsA (bits : List Bool) (tail : List VTok)
    (input output : List Bool) (env restore copy : List VTok) (depth : List Unit) :
    swapDataRunFrom (swapDataCfg (some .scanA) input output env
      (bits.map VTok.bit ++ tail) restore copy (() :: depth)) bits.length =
    some (swapDataCfg (some .scanA) input output env tail
      ((bits.map VTok.bit).reverse ++ restore) copy (() :: depth)) := by
  induction bits generalizing restore with
  | nil => simp [swapDataRunFrom, swapDataCfg]
  | cons bit bits ih =>
      rw [List.length_cons, show bits.length + 1 = 1 + bits.length by omega]
      apply run_add
      · exact run_one (step_bit true bit input output env _ restore copy depth)
      · simpa [List.reverse_cons, List.append_assoc] using ih (.bit bit :: restore)

private theorem scanBitsB (bits : List Bool) (tail : List VTok)
    (input output : List Bool) (env restore copy : List VTok) (depth : List Unit) :
    swapDataRunFrom (swapDataCfg (some .scanB) input output env
      (bits.map VTok.bit ++ tail) restore copy (() :: depth)) bits.length =
    some (swapDataCfg (some .scanB) input output env tail restore
      ((bits.map VTok.bit).reverse ++ copy) (() :: depth)) := by
  induction bits generalizing copy with
  | nil => simp [swapDataRunFrom, swapDataCfg]
  | cons bit bits ih =>
      rw [List.length_cons, show bits.length + 1 = 1 + bits.length by omega]
      apply run_add
      · exact run_one (step_bit false bit input output env _ restore copy depth)
      · simpa [List.reverse_cons, List.append_assoc] using ih (.bit bit :: copy)

mutual
  private theorem scanNestedA (value : V) (tail : List VTok)
      (input output : List Bool) (env restore copy : List VTok) (depth : List Unit) :
      swapDataRunFrom (swapDataCfg (some .scanA) input output env
        (encodeV value ++ tail) restore copy (() :: depth)) (encodeV value).length =
      some (swapDataCfg (some .scanA) input output env tail
        ((encodeV value).reverse ++ restore) copy (() :: depth)) := by
    cases value with
    | nat n =>
        have h₁ := run_one (step_open true .natOpen (Or.inl rfl) input output env
          (encodeNatPayload n ++ .close :: tail) restore copy depth)
        have h₂ := scanBitsA (BinaryCodec.writeNat n) (.close :: tail)
          input output env (.natOpen :: restore) copy (() :: depth)
        have h₃ := run_one (step_close_nested true input output env tail
          ((encodeNatPayload n).reverse ++ .natOpen :: restore) copy depth)
        have run := run_add h₁ (run_add h₂ h₃)
        simpa [encodeV, encodeNatPayload, List.reverse_append, List.append_assoc,
          Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using run
    | list values =>
        have h₁ := run_one (step_open true .listOpen (Or.inr rfl) input output env
          (values.flatMap encodeV ++ .close :: tail) restore copy depth)
        have h₂ := scanManyA values (.close :: tail) input output env
          (.listOpen :: restore) copy (() :: depth)
        have h₃ := run_one (step_close_nested true input output env tail
          ((values.flatMap encodeV).reverse ++ .listOpen :: restore) copy depth)
        simpa [encodeV, List.reverse_append, List.append_assoc,
          Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using run_add h₁ (run_add h₂ h₃)

  private theorem scanManyA (values : List V) (tail : List VTok)
      (input output : List Bool) (env restore copy : List VTok) (depth : List Unit) :
      swapDataRunFrom (swapDataCfg (some .scanA) input output env
        (values.flatMap encodeV ++ tail) restore copy (() :: depth))
        (values.flatMap encodeV).length =
      some (swapDataCfg (some .scanA) input output env tail
        ((values.flatMap encodeV).reverse ++ restore) copy (() :: depth)) := by
    cases values with
    | nil => simp [swapDataRunFrom, swapDataCfg]
    | cons value values =>
        simp only [List.flatMap_cons, List.length_append]
        apply run_add
        · simpa [List.append_assoc] using scanNestedA value
            (values.flatMap encodeV ++ tail) input output env restore copy depth
        · simpa [List.reverse_append, List.append_assoc] using scanManyA values tail
            input output env ((encodeV value).reverse ++ restore) copy depth
end

mutual
  private theorem scanNestedB (value : V) (tail : List VTok)
      (input output : List Bool) (env restore copy : List VTok) (depth : List Unit) :
      swapDataRunFrom (swapDataCfg (some .scanB) input output env
        (encodeV value ++ tail) restore copy (() :: depth)) (encodeV value).length =
      some (swapDataCfg (some .scanB) input output env tail restore
        ((encodeV value).reverse ++ copy) (() :: depth)) := by
    cases value with
    | nat n =>
        have h₁ := run_one (step_open false .natOpen (Or.inl rfl) input output env
          (encodeNatPayload n ++ .close :: tail) restore copy depth)
        have h₂ := scanBitsB (BinaryCodec.writeNat n) (.close :: tail)
          input output env restore (.natOpen :: copy) (() :: depth)
        have h₃ := run_one (step_close_nested false input output env tail restore
          ((encodeNatPayload n).reverse ++ .natOpen :: copy) depth)
        simpa [encodeV, encodeNatPayload, List.reverse_append, List.append_assoc,
          Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using run_add h₁ (run_add h₂ h₃)
    | list values =>
        have h₁ := run_one (step_open false .listOpen (Or.inr rfl) input output env
          (values.flatMap encodeV ++ .close :: tail) restore copy depth)
        have h₂ := scanManyB values (.close :: tail) input output env restore
          (.listOpen :: copy) (() :: depth)
        have h₃ := run_one (step_close_nested false input output env tail restore
          ((values.flatMap encodeV).reverse ++ .listOpen :: copy) depth)
        simpa [encodeV, List.reverse_append, List.append_assoc,
          Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using run_add h₁ (run_add h₂ h₃)

  private theorem scanManyB (values : List V) (tail : List VTok)
      (input output : List Bool) (env restore copy : List VTok) (depth : List Unit) :
      swapDataRunFrom (swapDataCfg (some .scanB) input output env
        (values.flatMap encodeV ++ tail) restore copy (() :: depth))
        (values.flatMap encodeV).length =
      some (swapDataCfg (some .scanB) input output env tail restore
        ((values.flatMap encodeV).reverse ++ copy) (() :: depth)) := by
    cases values with
    | nil => simp [swapDataRunFrom, swapDataCfg]
    | cons value values =>
        simp only [List.flatMap_cons, List.length_append]
        apply run_add
        · simpa [List.append_assoc] using scanNestedB value
            (values.flatMap encodeV ++ tail) input output env restore copy depth
        · simpa [List.reverse_append, List.append_assoc] using scanManyB values tail
            input output env restore ((encodeV value).reverse ++ copy) depth
end

private theorem scanRootA (value : V) (tail : List VTok)
    (input output : List Bool) (env restore copy : List VTok) :
    swapDataRunFrom (swapDataCfg (some .beginA) input output env
      (encodeV value ++ tail) restore copy []) (encodeV value).length =
    some (swapDataCfg (some .beginB) input output env tail
      ((encodeV value).reverse ++ restore) copy []) := by
  cases value with
  | nat n =>
      have h₁ := run_one (step_begin true .natOpen (Or.inl rfl) input output env
        (encodeNatPayload n ++ .close :: tail) restore copy)
      have h₂ := scanBitsA (BinaryCodec.writeNat n) (.close :: tail) input output env
        (.natOpen :: restore) copy []
      have h₃ := run_one (step_close_root true input output env tail
        ((encodeNatPayload n).reverse ++ .natOpen :: restore) copy)
      simpa [encodeV, encodeNatPayload, List.reverse_append, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using run_add h₁ (run_add h₂ h₃)
  | list values =>
      have h₁ := run_one (step_begin true .listOpen (Or.inr rfl) input output env
        (values.flatMap encodeV ++ .close :: tail) restore copy)
      have h₂ := scanManyA values (.close :: tail) input output env
        (.listOpen :: restore) copy []
      have h₃ := run_one (step_close_root true input output env tail
        ((values.flatMap encodeV).reverse ++ .listOpen :: restore) copy)
      simpa [encodeV, List.reverse_append, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using run_add h₁ (run_add h₂ h₃)

private theorem scanRootB (value : V) (tail : List VTok)
    (input output : List Bool) (env restore copy : List VTok) :
    swapDataRunFrom (swapDataCfg (some .beginB) input output env
      (encodeV value ++ tail) restore copy []) (encodeV value).length =
    some (swapDataCfg (some .emitA) input output env tail restore
      ((encodeV value).reverse ++ copy) []) := by
  cases value with
  | nat n =>
      have h₁ := run_one (step_begin false .natOpen (Or.inl rfl) input output env
        (encodeNatPayload n ++ .close :: tail) restore copy)
      have h₂ := scanBitsB (BinaryCodec.writeNat n) (.close :: tail) input output env
        restore (.natOpen :: copy) []
      have h₃ := run_one (step_close_root false input output env tail restore
        ((encodeNatPayload n).reverse ++ .natOpen :: copy))
      simpa [encodeV, encodeNatPayload, List.reverse_append, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using run_add h₁ (run_add h₂ h₃)
  | list values =>
      have h₁ := run_one (step_begin false .listOpen (Or.inr rfl) input output env
        (values.flatMap encodeV ++ .close :: tail) restore copy)
      have h₂ := scanManyB values (.close :: tail) input output env restore
        (.listOpen :: copy) []
      have h₃ := run_one (step_close_root false input output env tail restore
        ((values.flatMap encodeV).reverse ++ .listOpen :: copy))
      simpa [encodeV, List.reverse_append, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using run_add h₁ (run_add h₂ h₃)

private theorem step_emitA (tok : VTok) (input output : List Bool)
    (env values restore copy : List VTok) :
    (compile swapTopTwoValuesDataProg).step
      (swapDataCfg (some .emitA) input output env values (tok :: restore) copy []) =
    some (swapDataCfg (some .emitA) input output env (tok :: values) restore copy []) := by
  simp [swapTopTwoValuesDataProg, swapEmitA, swapDataCfg, swapTopTwoValuesStacks,
    swapTopTwoValuesInit, compile, dataLayout, DataKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  congr 3; funext key; cases key <;> rfl

private theorem step_emitA_nil (input output : List Bool)
    (env values copy : List VTok) :
    (compile swapTopTwoValuesDataProg).step
      (swapDataCfg (some .emitA) input output env values [] copy []) =
    some (swapDataCfg (some .emitB) input output env values [] copy []) := by
  simp [swapTopTwoValuesDataProg, swapEmitA, swapDataCfg, swapTopTwoValuesStacks,
    swapTopTwoValuesInit, compile, dataLayout, DataKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  rfl

private theorem step_emitB (tok : VTok) (input output : List Bool)
    (env values copy : List VTok) :
    (compile swapTopTwoValuesDataProg).step
      (swapDataCfg (some .emitB) input output env values [] (tok :: copy) []) =
    some (swapDataCfg (some .emitB) input output env (tok :: values) [] copy []) := by
  simp [swapTopTwoValuesDataProg, swapEmitB, swapDataCfg, swapTopTwoValuesStacks,
    swapTopTwoValuesInit, compile, dataLayout, DataKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  congr 3; funext key; cases key <;> rfl

private theorem step_emitB_nil (input output : List Bool)
    (env values : List VTok) :
    (compile swapTopTwoValuesDataProg).step
      (swapDataCfg (some .emitB) input output env values [] [] []) =
    some (swapDataCfg none input output env values [] [] []) := by
  simp [swapTopTwoValuesDataProg, swapEmitB, swapDataCfg, swapTopTwoValuesStacks,
    swapTopTwoValuesInit, compile, dataLayout, DataKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  rfl

private theorem emitA_all (restore : List VTok) (input output : List Bool)
    (env values copy : List VTok) :
    swapDataRunFrom
      (swapDataCfg (some .emitA) input output env values restore copy []) restore.length =
    some (swapDataCfg (some .emitA) input output env
      (restore.reverse ++ values) [] copy []) := by
  induction restore generalizing values with
  | nil => simp [swapDataRunFrom, swapDataCfg]
  | cons tok restore ih =>
      rw [List.length_cons, show restore.length + 1 = 1 + restore.length by omega]
      apply run_add
      · exact run_one (step_emitA tok input output env values restore copy)
      · simpa [List.reverse_cons, List.append_assoc] using ih (tok :: values)

private theorem emitB_all (copy : List VTok) (input output : List Bool)
    (env values : List VTok) :
    swapDataRunFrom
      (swapDataCfg (some .emitB) input output env values [] copy []) copy.length =
    some (swapDataCfg (some .emitB) input output env
      (copy.reverse ++ values) [] [] []) := by
  induction copy generalizing values with
  | nil => simp [swapDataRunFrom, swapDataCfg]
  | cons tok copy ih =>
      rw [List.length_cons, show copy.length + 1 = 1 + copy.length by omega]
      apply run_add
      · exact run_one (step_emitB tok input output env values copy)
      · simpa [List.reverse_cons, List.append_assoc] using ih (tok :: values)

def swapTopTwoValuesTime (a b : V) : Nat :=
  2 * (encodeV a).length + 2 * (encodeV b).length + 2

private theorem dataStacks_swap (input output : List Bool)
    (env values : List V) :
    dataStacks input output env values [] [] 0 =
      swapTopTwoValuesStacks input output (encodeValues env) (encodeValues values) [] [] [] := by
  funext key
  cases key <;> simp [dataStacks, swapTopTwoValuesStacks]
  rfl

theorem swapTopTwoValuesDataProg_run (a b : V) (rest env : List V)
    (input output : List Bool) :
    machineRun swapTopTwoValuesDataProg
      (dataStacks input output env (a :: b :: rest) [] [] 0)
      (swapTopTwoValuesTime a b) =
    some (haltCfg swapTopTwoValuesDataProg
      (dataStacks input output env (b :: a :: rest) [] [] 0)) := by
  rw [dataStacks_swap, dataStacks_swap]
  simp only [encodeValues_cons]
  change swapDataRunFrom
    (swapDataCfg (some .beginA) input output (encodeValues env)
      (encodeV a ++ (encodeV b ++ encodeValues rest)) [] [] [])
    (swapTopTwoValuesTime a b) =
    some (swapDataCfg none input output (encodeValues env)
      (encodeV b ++ (encodeV a ++ encodeValues rest)) [] [] [])
  have hA := scanRootA a (encodeV b ++ encodeValues rest)
    input output (encodeValues env) [] []
  have hB := scanRootB b (encodeValues rest)
    input output (encodeValues env) (encodeV a).reverse []
  have hEA := emitA_all (encodeV a).reverse input output (encodeValues env)
    (encodeValues rest) (encodeV b).reverse
  have hEA0 := run_one (step_emitA_nil input output (encodeValues env)
    (encodeV a ++ encodeValues rest) (encodeV b).reverse)
  have hEB := emitB_all (encodeV b).reverse input output (encodeValues env)
    (encodeV a ++ encodeValues rest)
  have hEB0 := run_one (step_emitB_nil input output (encodeValues env)
    (encodeV b ++ encodeV a ++ encodeValues rest))
  have hA' : swapDataRunFrom
      (swapDataCfg (some .beginA) input output (encodeValues env)
        (encodeV a ++ (encodeV b ++ encodeValues rest)) [] [] [])
      (encodeV a).length =
      some (swapDataCfg (some .beginB) input output (encodeValues env)
        (encodeV b ++ encodeValues rest) (encodeV a).reverse [] []) := by
    simpa using hA
  have hB' : swapDataRunFrom
      (swapDataCfg (some .beginB) input output (encodeValues env)
        (encodeV b ++ encodeValues rest) (encodeV a).reverse [] [])
      (encodeV b).length =
      some (swapDataCfg (some .emitA) input output (encodeValues env)
        (encodeValues rest) (encodeV a).reverse (encodeV b).reverse []) := by
    simpa using hB
  have hEA' : swapDataRunFrom
      (swapDataCfg (some .emitA) input output (encodeValues env)
        (encodeValues rest) (encodeV a).reverse (encodeV b).reverse [])
      (encodeV a).length =
      some (swapDataCfg (some .emitA) input output (encodeValues env)
        (encodeV a ++ encodeValues rest) [] (encodeV b).reverse []) := by
    simpa using hEA
  have hEB' : swapDataRunFrom
      (swapDataCfg (some .emitB) input output (encodeValues env)
        (encodeV a ++ encodeValues rest) [] (encodeV b).reverse [])
      (encodeV b).length =
      some (swapDataCfg (some .emitB) input output (encodeValues env)
        (encodeV b ++ (encodeV a ++ encodeValues rest)) [] [] []) := by
    simpa [List.append_assoc] using hEB
  have hEB0' : swapDataRunFrom
      (swapDataCfg (some .emitB) input output (encodeValues env)
        (encodeV b ++ (encodeV a ++ encodeValues rest)) [] [] []) 1 =
      some (swapDataCfg none input output (encodeValues env)
        (encodeV b ++ (encodeV a ++ encodeValues rest)) [] [] []) := by
    simpa [List.append_assoc] using hEB0
  have run := run_add hA'
    (run_add hB' (run_add hEA' (run_add hEA0 (run_add hEB' hEB0'))))
  rw [show swapTopTwoValuesTime a b =
      (encodeV a).length + ((encodeV b).length +
        ((encodeV a).length + (1 + ((encodeV b).length + 1)))) by
    simp [swapTopTwoValuesTime]
    omega]
  exact run

end RegisterAutomata.PSpace.Lang.Runtime
