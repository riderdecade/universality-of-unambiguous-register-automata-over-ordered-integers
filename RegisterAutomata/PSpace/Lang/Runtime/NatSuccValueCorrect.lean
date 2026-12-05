import RegisterAutomata.PSpace.Lang.Runtime.NatSuccValue
import RegisterAutomata.PSpace.Lang.Runtime.NatSuccFacts
import RegisterAutomata.PSpace.Machine.StmtSpace

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

private theorem runFrom_one {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {a b : NatSuccCfg P}
    (h : (compile (natSuccValueProg P)).step a = some b) :
    natSuccRunFrom P a 1 = some b := by
  simpa [natSuccRunFrom] using h

private theorem runFrom_add {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {a b c : NatSuccCfg P} {m n : Nat}
    (left : natSuccRunFrom P a m = some b)
    (right : natSuccRunFrom P b n = some c) :
    natSuccRunFrom P a (m + n) = some c := by
  rw [natSuccRunFrom, Nat.add_comm, Function.iterate_add_apply]
  rw [show (fun current => current.bind
      (compile (natSuccValueProg P)).step)^[m] (some a) = some b by
    simpa [natSuccRunFrom] using left]
  simpa [natSuccRunFrom] using right

def succScanVar (many carry : Bool) : NatSuccValueVar :=
  { natSuccInit with manyWidth := many, carry := carry }

private theorem step_outer {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env tail : List VTok)
    (restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (natSuccValueProg P)).step
      (natSuccCfg P (some .outer) natSuccInit input output env
        (.natOpen :: tail) restore copy depth frames) =
    some (natSuccCfg P (some .firstWidth) natSuccInit input output env
      tail restore copy depth frames) := by
  simp [natSuccValueProg, natSuccCfg, natSuccStacks, natSuccInit,
    NatSuccValueVar.isNatOpen, compile, vmLayout, VMKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_firstWidth {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env tail : List VTok)
    (restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (natSuccValueProg P)).step
      (natSuccCfg P (some .firstWidth) natSuccInit input output env
        (.bit true :: tail) restore copy depth frames) =
    some (natSuccCfg P (some .width) natSuccInit input output env tail
      (.bit true :: restore) copy (() :: depth) frames) := by
  simp [natSuccValueProg, natSuccCfg, natSuccStacks, natSuccInit,
    NatSuccValueVar.isTrue, compile, vmLayout, VMKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_width_true {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (many carry : Bool) (input output : List Bool)
    (env tail restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (natSuccValueProg P)).step
      (natSuccCfg P (some .width) (succScanVar many carry) input output env
        (.bit true :: tail) restore copy depth frames) =
    some (natSuccCfg P (some .width) (succScanVar true true) input output env
      tail (.bit true :: restore) copy (() :: depth) frames) := by
  cases many <;> cases carry <;>
    simp [natSuccValueProg, natSuccCfg, natSuccStacks, natSuccInit, succScanVar,
      NatSuccValueVar.isTrue, compile, vmLayout, VMKey.Alphabet,
      Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext key <;> cases key <;> rfl

private theorem step_width_false {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (many carry : Bool) (input output : List Bool)
    (env tail restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (natSuccValueProg P)).step
      (natSuccCfg P (some .width) (succScanVar many carry) input output env
        (.bit false :: tail) restore copy depth frames) =
    some (natSuccCfg P (some .payload) (succScanVar many true) input output env
      tail restore copy depth frames) := by
  cases many <;> cases carry <;>
    simp [natSuccValueProg, natSuccCfg, natSuccStacks, natSuccInit, succScanVar,
      NatSuccValueVar.isTrue, NatSuccValueVar.isFalse, compile, vmLayout,
      VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext key <;> cases key <;> rfl

private def carryBit (carry bit : Bool) : Bool := carry && bit
private def outBit (carry bit : Bool) : Bool := if carry then !bit else bit
private def lastVar (many carry bit : Bool) : NatSuccValueVar :=
  { succScanVar many carry with tok := some (.bit bit), present := false }

private theorem step_payload_more {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (many carry bit : Bool) (input output : List Bool)
    (env tail restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (natSuccValueProg P)).step
      (natSuccCfg P (some .payload) (succScanVar many carry) input output env
        (.bit bit :: tail) restore copy (() :: () :: depth) frames) =
    some (natSuccCfg P (some .payload) (succScanVar many (carryBit carry bit))
      input output env tail restore (.bit (outBit carry bit) :: copy)
      (() :: depth) frames) := by
  cases many <;> cases carry <;> cases bit <;>
    simp [natSuccValueProg, natSuccCfg, natSuccStacks, natSuccInit, succScanVar,
      carryBit, outBit, NatSuccValueVar.isBit, NatSuccValueVar.outputTok,
      NatSuccValueVar.inputBit, NatSuccValueVar.nextCarry, compile, vmLayout,
      VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext key <;> cases key <;> rfl

private theorem step_payload_last {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (many carry bit : Bool)
    (valid : many = false ∨ bit = true) (input output : List Bool)
    (env tail restore copy : List VTok) (frames : List (FrameTok P)) :
    (compile (natSuccValueProg P)).step
      (natSuccCfg P (some .payload) (succScanVar many carry) input output env
        (.bit bit :: tail) restore copy [()] frames) =
    some (natSuccCfg P (some .close)
      (lastVar many (carryBit carry bit) bit) input output env tail restore
      (.bit (outBit carry bit) :: copy) [] frames) := by
  cases many <;> cases carry <;> cases bit <;> simp_all [carryBit, outBit] <;>
    simp [natSuccValueProg, natSuccCfg, natSuccStacks, natSuccInit, succScanVar,
      lastVar,
      NatSuccValueVar.isBit, NatSuccValueVar.outputTok,
      NatSuccValueVar.inputBit, NatSuccValueVar.nextCarry,
      NatSuccValueVar.validLast, NatSuccValueVar.isTrue, compile, vmLayout,
      VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext key <;> cases key <;> rfl

private theorem step_close_false {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (many bit : Bool) (input output : List Bool)
    (env tail restore copy : List VTok) (frames : List (FrameTok P)) :
    (compile (natSuccValueProg P)).step
      (natSuccCfg P (some .close) (lastVar many false bit) input output env
        (.close :: tail) restore copy [] frames) =
    some (natSuccCfg P (some .emitPayload) natSuccInit input output env
      (.close :: tail) restore copy [] frames) := by
  cases many <;> cases bit <;>
    simp [natSuccValueProg, natSuccCfg, natSuccStacks, natSuccInit, lastVar,
      succScanVar, NatSuccValueVar.isClose, compile, vmLayout, VMKey.Alphabet,
      Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext key <;> cases key <;> rfl

private theorem step_close_true {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (many bit : Bool) (input output : List Bool)
    (env tail restore copy : List VTok) (frames : List (FrameTok P)) :
    (compile (natSuccValueProg P)).step
      (natSuccCfg P (some .close) (lastVar many true bit) input output env
        (.close :: tail) restore copy [] frames) =
    some (natSuccCfg P (some .emitPayload) natSuccInit input output env
      (.close :: tail) (.bit true :: restore) (.bit true :: copy) [] frames) := by
  cases many <;> cases bit <;>
    simp [natSuccValueProg, natSuccCfg, natSuccStacks, natSuccInit, lastVar,
      succScanVar, NatSuccValueVar.isClose, compile, vmLayout, VMKey.Alphabet,
      Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext key <;> cases key <;> rfl

private theorem step_emitPayload_cons {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (tok : VTok) (input output : List Bool)
    (env values restore source : List VTok) (frames : List (FrameTok P)) :
    (compile (natSuccValueProg P)).step
      (natSuccCfg P (some .emitPayload) natSuccInit input output env values
        restore (tok :: source) [] frames) =
    some (natSuccCfg P (some .emitPayload) natSuccInit input output env
      (tok :: values) restore source [] frames) := by
  cases tok <;>
    simp [natSuccValueProg, natSuccCfg, natSuccStacks, natSuccInit, compile,
      vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext key <;> cases key <;> rfl

private theorem step_emitPayload_nil {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values restore : List VTok)
    (frames : List (FrameTok P)) :
    (compile (natSuccValueProg P)).step
      (natSuccCfg P (some .emitPayload) natSuccInit input output env values
        restore [] [] frames) =
    some (natSuccCfg P (some .delimiter) natSuccInit input output env values
      restore [] [] frames) := by
  simp [natSuccValueProg, natSuccCfg, natSuccStacks, natSuccInit, compile,
    vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  rfl

private theorem step_delimiter {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values restore : List VTok)
    (frames : List (FrameTok P)) :
    (compile (natSuccValueProg P)).step
      (natSuccCfg P (some .delimiter) natSuccInit input output env values
        restore [] [] frames) =
    some (natSuccCfg P (some .emitWidth) natSuccInit input output env
      (.bit false :: values) restore [] [] frames) := by
  simp [natSuccValueProg, natSuccCfg, natSuccStacks, natSuccInit, compile,
    vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_emitWidth_cons {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (tok : VTok) (input output : List Bool)
    (env values source : List VTok) (frames : List (FrameTok P)) :
    (compile (natSuccValueProg P)).step
      (natSuccCfg P (some .emitWidth) natSuccInit input output env values
        (tok :: source) [] [] frames) =
    some (natSuccCfg P (some .emitWidth) natSuccInit input output env
      (.bit true :: values) source [] [] frames) := by
  cases tok <;>
    simp [natSuccValueProg, natSuccCfg, natSuccStacks, natSuccInit, compile,
      vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext key <;> cases key <;> rfl

private theorem step_emitWidth_nil {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List VTok)
    (frames : List (FrameTok P)) :
    (compile (natSuccValueProg P)).step
      (natSuccCfg P (some .emitWidth) natSuccInit input output env values
        [] [] [] frames) =
    some (natSuccCfg P none natSuccInit input output env
      (.natOpen :: values) [] [] [] frames) := by
  simp [natSuccValueProg, natSuccCfg, natSuccStacks, natSuccInit, compile,
    vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem replicate_cons_self {α : Type} (a : α) (count : Nat)
    (tail : List α) :
    List.replicate count a ++ a :: tail =
      a :: (List.replicate count a ++ tail) := by
  induction count with
  | zero => rfl
  | succ count ih => simp [List.replicate_succ, ih]

private theorem width_trues {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (count : Nat) (input output : List Bool)
    (env tail restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    natSuccRunFrom P
      (natSuccCfg P (some .width) (succScanVar true true) input output env
        (List.replicate count (.bit true) ++ tail) restore copy depth frames)
      count =
    some (natSuccCfg P (some .width) (succScanVar true true) input output env
      tail (List.replicate count (.bit true) ++ restore) copy
      (List.replicate count () ++ depth) frames) := by
  induction count generalizing restore depth with
  | zero => simp [natSuccRunFrom, natSuccCfg]
  | succ count ih =>
      rw [List.replicate_succ, List.cons_append,
        show count + 1 = 1 + count by omega]
      apply runFrom_add
      · exact runFrom_one (step_width_true P true true input output env
          (List.replicate count (.bit true) ++ tail) restore copy depth frames)
      · have hdepth : List.replicate (1 + count) () ++ depth =
            () :: (List.replicate count () ++ depth) := by
          rw [show 1 + count = count + 1 by omega, List.replicate_succ]
          rfl
        rw [hdepth]
        simpa [List.replicate_succ, List.append_assoc,
          replicate_cons_self] using
          ih (.bit true :: restore) (() :: depth)

private theorem emitPayload_all {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (source : List VTok) (input output : List Bool)
    (env values restore : List VTok) (frames : List (FrameTok P)) :
    natSuccRunFrom P
      (natSuccCfg P (some .emitPayload) natSuccInit input output env values
        restore source [] frames) source.length =
    some (natSuccCfg P (some .emitPayload) natSuccInit input output env
      (source.reverse ++ values) restore [] [] frames) := by
  induction source generalizing values with
  | nil => simp [natSuccRunFrom, natSuccCfg]
  | cons tok source ih =>
      rw [List.length_cons, show source.length + 1 = 1 + source.length by omega]
      apply runFrom_add
      · exact runFrom_one (step_emitPayload_cons P tok input output env
          values restore source frames)
      · simpa [List.reverse_cons, List.append_assoc] using ih (tok :: values)

private theorem emitWidth_all {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (source : List VTok) (input output : List Bool)
    (env values : List VTok) (frames : List (FrameTok P)) :
    natSuccRunFrom P
      (natSuccCfg P (some .emitWidth) natSuccInit input output env values
        source [] [] frames) source.length =
    some (natSuccCfg P (some .emitWidth) natSuccInit input output env
      (List.replicate source.length (.bit true) ++ values) [] [] [] frames) := by
  induction source generalizing values with
  | nil => simp [natSuccRunFrom, natSuccCfg]
  | cons tok source ih =>
      rw [List.length_cons, show source.length + 1 = 1 + source.length by omega]
      apply runFrom_add
      · exact runFrom_one (step_emitWidth_cons P tok input output env
          values source frames)
      · have hvalues :
            List.replicate (1 + source.length) (.bit true) ++ values =
              .bit true ::
                (List.replicate source.length (.bit true) ++ values) := by
          rw [show 1 + source.length = source.length + 1 by omega,
            List.replicate_succ]
          rfl
        rw [hvalues]
        simpa [List.replicate_succ, List.append_assoc,
          replicate_cons_self] using
          ih (.bit true :: values)

private theorem payload_front {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (bits : List Bool) (last many carry : Bool)
    (input output : List Bool) (env tail restore copy : List VTok)
    (frames : List (FrameTok P)) :
    natSuccRunFrom P
      (natSuccCfg P (some .payload) (succScanVar many carry) input output env
        (bits.map VTok.bit ++ .bit last :: tail) restore copy
        (List.replicate (bits.length + 1) ()) frames)
      bits.length =
    some (natSuccCfg P (some .payload)
      (succScanVar many (carryPayload carry bits).1) input output env
      (.bit last :: tail) restore
      (((carryPayload carry bits).2.map VTok.bit).reverse ++ copy)
      [()] frames) := by
  induction bits generalizing carry copy with
  | nil =>
      cases carry <;> simp [natSuccRunFrom, natSuccCfg, carryPayload]
  | cons bit bits ih =>
      rw [List.map_cons, List.cons_append, List.length_cons,
        show bits.length + 1 = 1 + bits.length by omega]
      have hdepth : List.replicate (1 + bits.length + 1) () =
          () :: () :: List.replicate bits.length () := by
        rw [show 1 + bits.length + 1 = bits.length + 2 by omega]
        simp [List.replicate_succ]
      rw [hdepth]
      apply runFrom_add
      · exact runFrom_one (step_payload_more P many carry bit input output env
          (bits.map VTok.bit ++ .bit last :: tail) restore copy
          (List.replicate bits.length ()) frames)
      · have h :=
            ih (carryBit carry bit) (.bit (outBit carry bit) :: copy)
        rw [List.replicate_succ] at h
        cases carry <;> cases bit <;>
          simpa [carryPayload, carryBit, outBit, List.reverse_cons,
            List.append_assoc] using h

theorem succ_many_run_shape {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (d : Nat) (front : List Bool)
    (hfront : front.length = d + 1) (input output : List Bool)
    (env rest : List VTok) (frames : List (FrameTok P)) :
    let bits := front ++ [true]
    let carried := carryPayload true bits
    let outBits := carried.2 ++ if carried.1 then [true] else []
    let inputTokens : List VTok := .natOpen :: .bit true ::
      (List.replicate (d + 1) (.bit true) ++ .bit false ::
        (bits.map VTok.bit ++ [.close]))
    let outputTokens : List VTok := .natOpen ::
      (List.replicate (d + 2 + if carried.1 then 1 else 0) (.bit true) ++
        .bit false :: (outBits.map VTok.bit ++ [.close]))
    natSuccRunFrom P
      (natSuccCfg P (some .outer) natSuccInit input output env
        (inputTokens ++ rest) [] [] [] frames)
      (inputTokens.length + outputTokens.length) =
    some (natSuccCfg P none natSuccInit input output env
      (outputTokens ++ rest) [] [] [] frames) := by
  dsimp only
  let middle := carryPayload true front
  let carried := carryPayload true (front ++ [true])
  let widthRestore : List VTok :=
    List.replicate d (.bit true) ++ [.bit true, .bit true]
  let inputTokens : List VTok := .natOpen :: .bit true ::
    (List.replicate (d + 1) (.bit true) ++ .bit false ::
      ((front ++ [true]).map VTok.bit ++ [.close]))
  have h0 := runFrom_one (step_outer P input output env
    (.bit true :: (List.replicate (d + 1) (.bit true) ++ .bit false ::
      ((front ++ [true]).map VTok.bit ++ [.close]) ++ rest)) [] [] [] frames)
  have h1 := runFrom_one (step_firstWidth P input output env
    (List.replicate (d + 1) (.bit true) ++ .bit false ::
      ((front ++ [true]).map VTok.bit ++ [.close]) ++ rest) [] [] [] frames)
  have h2 := runFrom_one (step_width_true P false true input output env
    (List.replicate d (.bit true) ++ .bit false ::
      ((front ++ [true]).map VTok.bit ++ [.close]) ++ rest)
    [.bit true] [] [()] frames)
  have hw := width_trues P d input output env
    (.bit false :: ((front ++ [true]).map VTok.bit ++ [.close]) ++ rest)
    [.bit true, .bit true] [] [(), ()] frames
  have hd := runFrom_one (step_width_false P true true input output env
    ((front ++ [true]).map VTok.bit ++ [.close] ++ rest)
    widthRestore [] (List.replicate (d + 2) ()) frames)
  have hp := payload_front P front true true true input output env
    (.close :: rest) widthRestore [] frames
  have hl := runFrom_one (step_payload_last P true middle.1 true (Or.inr rfl)
    input output env (.close :: rest) widthRestore
    ((middle.2.map VTok.bit).reverse) frames)
  have hcarry : carried =
      (middle.1, middle.2 ++ [outBit middle.1 true]) := by
    rw [show carried = carryPayload true (front ++ [true]) by rfl,
      carryPayload_append]
    cases hm : middle.1 <;>
      simp [middle, hm, carryPayload, outBit]
  have h0' := by
    simpa only [List.replicate_succ, List.append_assoc] using h0
  have h1' := by
    simpa only [List.replicate_succ, List.append_assoc] using h1
  have h2' := by
    simpa only [List.append_assoc] using h2
  have hwidth := runFrom_add
    (runFrom_add (runFrom_add h0' h1') h2') hw
  have hdepth : List.replicate d () ++ [(), ()] =
      List.replicate (d + 2) () := by
    rw [List.replicate_add]
    rfl
  rw [hdepth] at hwidth
  have hd' := by
    simpa only [widthRestore] using hd
  have hscan := runFrom_add hwidth hd'
  rw [← hdepth] at hscan
  have hmap :
      (front ++ [true]).map VTok.bit ++ [.close] ++ rest =
        front.map VTok.bit ++ .bit true :: .close :: rest := by
    simp [List.map_append, List.append_assoc]
  rw [hmap] at hscan
  have hp' := by
    simpa [widthRestore, hfront, List.replicate_add, List.map_append,
      List.append_assoc] using hp
  have hthroughPayload := runFrom_add (runFrom_add hscan hp') (by
    simpa [middle, List.append_assoc] using hl)
  cases hc : carried.1 with
  | false =>
      have hm : middle.1 = false := by
        have hfst := congrArg Prod.fst hcarry
        simp [hc] at hfst
        exact hfst
      have hcstep := runFrom_one (step_close_false P true true input output env
        rest widthRestore ((carried.2.map VTok.bit).reverse) frames)
      have hall := runFrom_add hthroughPayload (by
        simpa [carried, middle, hc, hm, hcarry, carryBit,
          List.reverse_append, outBit,
          List.append_assoc] using hcstep)
      have hemit := emitPayload_all P ((carried.2.map VTok.bit).reverse)
        input output env (.close :: rest) widthRestore frames
      have hnil := runFrom_one (step_emitPayload_nil P input output env
        (carried.2.map VTok.bit ++ .close :: rest) widthRestore frames)
      have hdelim := runFrom_one (step_delimiter P input output env
        (carried.2.map VTok.bit ++ .close :: rest) widthRestore frames)
      have hwidth := emitWidth_all P widthRestore input output env
        (.bit false :: carried.2.map VTok.bit ++ .close :: rest) frames
      have hhalt := runFrom_one (step_emitWidth_nil P input output env
        (List.replicate widthRestore.length (.bit true) ++
          .bit false :: carried.2.map VTok.bit ++ .close :: rest) frames)
      simp [carried, middle, hcarry, hm, outBit, List.reverse_append,
        List.map_append, List.append_assoc] at hemit hnil hdelim hwidth hhalt
      have total := runFrom_add (runFrom_add (runFrom_add
        (runFrom_add (runFrom_add hall hemit) hnil) hdelim) hwidth) hhalt
      convert total using 1 <;>
        simp [widthRestore, carried, middle, hm, hcarry,
          outBit, hfront, carryPayload_length, List.map_append,
          List.append_assoc, List.replicate_add,
          replicate_cons_self]
      congr 1
      omega

  | true =>
      have hm : middle.1 = true := by
        have hfst := congrArg Prod.fst hcarry
        simp [hc] at hfst
        exact hfst
      have hcstep := runFrom_one (step_close_true P true true input output env
        rest widthRestore ((carried.2.map VTok.bit).reverse) frames)
      have hall := runFrom_add hthroughPayload (by
        simpa [carried, middle, hc, hm, hcarry, carryBit,
          List.reverse_append, outBit,
          List.append_assoc] using hcstep)
      let source : List VTok :=
        .bit true :: (carried.2.map VTok.bit).reverse
      have hemit := emitPayload_all P source input output env (.close :: rest)
        (.bit true :: widthRestore) frames
      have hnil := runFrom_one (step_emitPayload_nil P input output env
        ((carried.2 ++ [true]).map VTok.bit ++ .close :: rest)
        (.bit true :: widthRestore) frames)
      have hdelim := runFrom_one (step_delimiter P input output env
        ((carried.2 ++ [true]).map VTok.bit ++ .close :: rest)
        (.bit true :: widthRestore) frames)
      have hwidth := emitWidth_all P (.bit true :: widthRestore) input output env
        (.bit false :: (carried.2 ++ [true]).map VTok.bit ++ .close :: rest)
        frames
      have hhalt := runFrom_one (step_emitWidth_nil P input output env
        (List.replicate (widthRestore.length + 1) (.bit true) ++
          .bit false :: (carried.2 ++ [true]).map VTok.bit ++
            .close :: rest) frames)
      simp [source, carried, middle, hcarry, hm, outBit,
        List.reverse_append, List.map_append, List.append_assoc] at hemit hnil hdelim hwidth hhalt
      have total := runFrom_add (runFrom_add (runFrom_add
        (runFrom_add (runFrom_add hall hemit) hnil) hdelim) hwidth) hhalt
      convert total using 1 <;>
        simp [widthRestore, carried, middle, hm,
          hcarry, outBit, hfront, carryPayload_length, List.map_append,
          List.append_assoc, List.replicate_add,
          replicate_cons_self]
      congr 1
      omega

theorem succ_zero_run_shape {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env rest : List VTok)
    (frames : List (FrameTok P)) :
    natSuccRunFrom P (natSuccCfg P (some .outer) natSuccInit input output env
      ([.natOpen, .bit true, .bit false, .bit false, .close] ++ rest)
      [] [] [] frames) 10 =
    some (natSuccCfg P none natSuccInit input output env
      ([.natOpen, .bit true, .bit false, .bit true, .close] ++ rest)
      [] [] [] frames) := by
  have h0 := runFrom_one (step_outer P input output env
    ([.bit true, .bit false, .bit false, .close] ++ rest) [] [] [] frames)
  have h1 := runFrom_one (step_firstWidth P input output env
    ([.bit false, .bit false, .close] ++ rest) [] [] [] frames)
  have hd := runFrom_one (step_width_false P false true input output env
    ([.bit false, .close] ++ rest) [.bit true] [] [()] frames)
  have hp := runFrom_one (step_payload_last P false true false (Or.inl rfl)
    input output env ([.close] ++ rest) [.bit true] [] frames)
  have hc := runFrom_one (step_close_false P false false input output env rest
    [.bit true] [.bit true] frames)
  have he := emitPayload_all P [.bit true] input output env (.close :: rest)
    [.bit true] frames
  have hn := runFrom_one (step_emitPayload_nil P input output env
    ([.bit true, .close] ++ rest) [.bit true] frames)
  have hd' := runFrom_one (step_delimiter P input output env
    ([.bit true, .close] ++ rest) [.bit true] frames)
  have hw := emitWidth_all P [.bit true] input output env
    ([.bit false, .bit true, .close] ++ rest) frames
  have hh := runFrom_one (step_emitWidth_nil P input output env
    ([.bit true, .bit false, .bit true, .close] ++ rest) frames)
  simpa [succScanVar, natSuccInit, carryBit, outBit, List.append_assoc] using
    runFrom_add (runFrom_add (runFrom_add (runFrom_add (runFrom_add
      (runFrom_add (runFrom_add (runFrom_add (runFrom_add h0 h1) hd) hp) hc)
        he) hn) hd') hw) hh

theorem succ_one_run_shape {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env rest : List VTok)
    (frames : List (FrameTok P)) :
    natSuccRunFrom P (natSuccCfg P (some .outer) natSuccInit input output env
      ([.natOpen, .bit true, .bit false, .bit true, .close] ++ rest)
      [] [] [] frames) 12 =
    some (natSuccCfg P none natSuccInit input output env
      ([.natOpen, .bit true, .bit true, .bit false,
        .bit false, .bit true, .close] ++ rest) [] [] [] frames) := by
  have h0 := runFrom_one (step_outer P input output env
    ([.bit true, .bit false, .bit true, .close] ++ rest) [] [] [] frames)
  have h1 := runFrom_one (step_firstWidth P input output env
    ([.bit false, .bit true, .close] ++ rest) [] [] [] frames)
  have hd := runFrom_one (step_width_false P false true input output env
    ([.bit true, .close] ++ rest) [.bit true] [] [()] frames)
  have hp := runFrom_one (step_payload_last P false true true (Or.inl rfl)
    input output env ([.close] ++ rest) [.bit true] [] frames)
  have hc := runFrom_one (step_close_true P false true input output env rest
    [.bit true] [.bit false] frames)
  have he := emitPayload_all P [.bit true, .bit false] input output env
    (.close :: rest) [.bit true, .bit true] frames
  have hn := runFrom_one (step_emitPayload_nil P input output env
    ([.bit false, .bit true, .close] ++ rest) [.bit true, .bit true] frames)
  have hd' := runFrom_one (step_delimiter P input output env
    ([.bit false, .bit true, .close] ++ rest) [.bit true, .bit true] frames)
  have hw := emitWidth_all P [.bit true, .bit true] input output env
    ([.bit false, .bit false, .bit true, .close] ++ rest) frames
  have hh := runFrom_one (step_emitWidth_nil P input output env
    ([.bit true, .bit true, .bit false, .bit false, .bit true, .close] ++ rest)
    frames)
  simpa [succScanVar, natSuccInit, carryBit, outBit, List.append_assoc] using
    runFrom_add (runFrom_add (runFrom_add (runFrom_add (runFrom_add
      (runFrom_add (runFrom_add (runFrom_add (runFrom_add h0 h1) hd) hp) hc)
        he) hn) hd') hw) hh

end RegisterAutomata.PSpace.Lang.Runtime
