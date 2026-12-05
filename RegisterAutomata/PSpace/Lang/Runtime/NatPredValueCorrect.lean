import RegisterAutomata.PSpace.Lang.Runtime.NatPredValue
import RegisterAutomata.PSpace.Lang.Runtime.NatPredFacts
import RegisterAutomata.PSpace.Machine.StmtSpace

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

private theorem runFrom_one {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {a b : NatPredCfg P}
    (h : (compile (natPredValueProg P)).step a = some b) :
    natPredRunFrom P a 1 = some b := by
  simpa [natPredRunFrom] using h

private theorem runFrom_add {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {a b c : NatPredCfg P} {m n : Nat}
    (left : natPredRunFrom P a m = some b)
    (right : natPredRunFrom P b n = some c) :
    natPredRunFrom P a (m + n) = some c := by
  rw [natPredRunFrom, Nat.add_comm, Function.iterate_add_apply]
  rw [show (fun current => current.bind
      (compile (natPredValueProg P)).step)^[m] (some a) = some b by
    simpa [natPredRunFrom] using left]
  simpa [natPredRunFrom] using right

def predScanVar (many carry : Bool) : NatPredValueVar :=
  { natPredInit with manyWidth := many, borrow := carry }

private theorem step_outer {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env tail : List VTok)
    (restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (natPredValueProg P)).step
      (natPredCfg P (some .outer) natPredInit input output env
        (.natOpen :: tail) restore copy depth frames) =
    some (natPredCfg P (some .firstWidth) natPredInit input output env
      tail restore copy depth frames) := by
  simp [natPredValueProg, natPredCfg, natPredStacks, natPredInit,
    NatPredValueVar.isNatOpen, compile, vmLayout, VMKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_firstWidth {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env tail : List VTok)
    (restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (natPredValueProg P)).step
      (natPredCfg P (some .firstWidth) natPredInit input output env
        (.bit true :: tail) restore copy depth frames) =
    some (natPredCfg P (some .width) natPredInit input output env tail
      (.bit true :: restore) copy (() :: depth) frames) := by
  simp [natPredValueProg, natPredCfg, natPredStacks, natPredInit,
    NatPredValueVar.isTrue, compile, vmLayout, VMKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_width_true {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (many carry : Bool) (input output : List Bool)
    (env tail restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (natPredValueProg P)).step
      (natPredCfg P (some .width) (predScanVar many carry) input output env
        (.bit true :: tail) restore copy depth frames) =
    some (natPredCfg P (some .width) (predScanVar true true) input output env
      tail (.bit true :: restore) copy (() :: depth) frames) := by
  cases many <;> cases carry <;>
    simp [natPredValueProg, natPredCfg, natPredStacks, natPredInit, predScanVar,
      NatPredValueVar.isTrue, compile, vmLayout, VMKey.Alphabet,
      Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext key <;> cases key <;> rfl

private theorem step_width_false {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (many carry : Bool) (input output : List Bool)
    (env tail restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (natPredValueProg P)).step
      (natPredCfg P (some .width) (predScanVar many carry) input output env
        (.bit false :: tail) restore copy depth frames) =
    some (natPredCfg P (some .payload) (predScanVar many true) input output env
      tail restore copy depth frames) := by
  cases many <;> cases carry <;>
    simp [natPredValueProg, natPredCfg, natPredStacks, natPredInit, predScanVar,
      NatPredValueVar.isTrue, NatPredValueVar.isFalse, compile, vmLayout,
      VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext key <;> cases key <;> rfl

private def borrowBit (carry bit : Bool) : Bool := carry && !bit
private def predOutBit (carry bit : Bool) : Bool := if carry then !bit else bit
private def lastVar (many carry bit out : Bool) : NatPredValueVar :=
  { tok := some (.bit bit), present := false, manyWidth := many,
    borrow := carry, lastOut := out }

private theorem step_payload_more {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (many carry bit : Bool) (input output : List Bool)
    (env tail restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (natPredValueProg P)).step
      (natPredCfg P (some .payload) (predScanVar many carry) input output env
        (.bit bit :: tail) restore copy (() :: () :: depth) frames) =
    some (natPredCfg P (some .payload) (predScanVar many (borrowBit carry bit))
      input output env tail restore (.bit (predOutBit carry bit) :: copy)
      (() :: depth) frames) := by
  cases many <;> cases carry <;> cases bit <;>
    simp [natPredValueProg, natPredCfg, natPredStacks, natPredInit, predScanVar,
      borrowBit, predOutBit, NatPredValueVar.isBit, NatPredValueVar.outputTok,
      NatPredValueVar.inputBit, NatPredValueVar.outputBit,
      NatPredValueVar.nextBorrow, compile, vmLayout,
      VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext key <;> cases key <;> rfl

private theorem step_payload_last {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (many carry bit : Bool)
    (valid : many = false ∨ bit = true) (input output : List Bool)
    (env tail restore copy : List VTok) (frames : List (FrameTok P)) :
    (compile (natPredValueProg P)).step
      (natPredCfg P (some .payload) (predScanVar many carry) input output env
        (.bit bit :: tail) restore copy [()] frames) =
    some (natPredCfg P (some .close)
      (lastVar many (borrowBit carry bit) bit (predOutBit carry bit))
        input output env tail restore
      (.bit (predOutBit carry bit) :: copy) [] frames) := by
  cases many <;> cases carry <;> cases bit <;> simp_all [borrowBit, predOutBit] <;>
    simp [natPredValueProg, natPredCfg, natPredStacks, natPredInit, predScanVar,
      lastVar,
      NatPredValueVar.isBit, NatPredValueVar.outputTok,
      NatPredValueVar.inputBit, NatPredValueVar.outputBit,
      NatPredValueVar.nextBorrow,
      NatPredValueVar.validLast, NatPredValueVar.isTrue, compile, vmLayout,
      VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext key <;> cases key <;> rfl

private theorem step_close_normal {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (many bit out : Bool) (normal : many = false ∨ out = true)
    (input output : List Bool) (env tail restore copy : List VTok)
    (frames : List (FrameTok P)) :
    (compile (natPredValueProg P)).step
      (natPredCfg P (some .close) (lastVar many false bit out) input output env
        (.close :: tail) restore copy [] frames) =
    some (natPredCfg P (some .emitPayload) natPredInit input output env
      (.close :: tail) restore copy [] frames) := by
  cases many <;> cases bit <;> cases out <;> simp_all <;>
    simp [natPredValueProg, natPredCfg, natPredStacks, natPredInit, lastVar,
      NatPredValueVar.isClose, NatPredValueVar.shouldShrink,
      compile, vmLayout, VMKey.Alphabet, Turing.TM2.step,
      Turing.TM2.stepAux] <;>
    congr 3 <;> funext key <;> cases key <;> rfl

private theorem step_close_shrink {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env tail restore copy : List VTok) (frames : List (FrameTok P)) :
    (compile (natPredValueProg P)).step
      (natPredCfg P (some .close) (lastVar true false true false)
        input output env (.close :: tail) restore copy [] frames) =
    some (natPredCfg P (some .shrinkPayload)
      { lastVar true false true false with tok := some .close, present := true }
      input output env tail restore copy [] frames) := by
  simp [natPredValueProg, natPredCfg, natPredStacks, natPredInit, lastVar,
    NatPredValueVar.isClose, NatPredValueVar.shouldShrink,
    compile, vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_close_borrow {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (many bit out : Bool) (input output : List Bool)
    (env tail restore copy : List VTok) (frames : List (FrameTok P)) :
    (compile (natPredValueProg P)).step
      (natPredCfg P (some .close) (lastVar many true bit out) input output env
        (.close :: tail) restore copy [] frames) =
    some (natPredCfg P (some .fail)
      { lastVar many true bit out with tok := some .close, present := true }
      input output env tail restore copy [] frames) := by
  cases many <;> cases bit <;> cases out <;>
    simp [natPredValueProg, natPredCfg, natPredStacks, natPredInit, lastVar,
      NatPredValueVar.isClose, compile, vmLayout, VMKey.Alphabet,
      Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext key <;> cases key <;> rfl

private theorem step_shrinkPayload {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (v : NatPredValueVar) (input output : List Bool)
    (env values restore copy : List VTok) (frames : List (FrameTok P)) :
    (compile (natPredValueProg P)).step
      (natPredCfg P (some .shrinkPayload) v input output env values restore
        (.bit false :: copy) [] frames) =
    some (natPredCfg P (some .shrinkWidth) v input output env values restore
      copy [] frames) := by
  simp [natPredValueProg, natPredCfg, natPredStacks, compile, vmLayout,
    VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_shrinkWidth {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (v : NatPredValueVar) (input output : List Bool)
    (env values restore copy : List VTok) (frames : List (FrameTok P)) :
    (compile (natPredValueProg P)).step
      (natPredCfg P (some .shrinkWidth) v input output env values
        (.bit true :: restore) copy [] frames) =
    some (natPredCfg P (some .emitPayload) natPredInit input output env
      (.close :: values) restore copy [] frames) := by
  simp [natPredValueProg, natPredCfg, natPredStacks, natPredInit, compile,
    vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_emitPayload_cons {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (tok : VTok) (input output : List Bool)
    (env values restore source : List VTok) (frames : List (FrameTok P)) :
    (compile (natPredValueProg P)).step
      (natPredCfg P (some .emitPayload) natPredInit input output env values
        restore (tok :: source) [] frames) =
    some (natPredCfg P (some .emitPayload) natPredInit input output env
      (tok :: values) restore source [] frames) := by
  cases tok <;>
    simp [natPredValueProg, natPredCfg, natPredStacks, natPredInit, compile,
      vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext key <;> cases key <;> rfl

private theorem step_emitPayload_nil {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values restore : List VTok)
    (frames : List (FrameTok P)) :
    (compile (natPredValueProg P)).step
      (natPredCfg P (some .emitPayload) natPredInit input output env values
        restore [] [] frames) =
    some (natPredCfg P (some .delimiter) natPredInit input output env values
      restore [] [] frames) := by
  simp [natPredValueProg, natPredCfg, natPredStacks, natPredInit, compile,
    vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  rfl

private theorem step_delimiter {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values restore : List VTok)
    (frames : List (FrameTok P)) :
    (compile (natPredValueProg P)).step
      (natPredCfg P (some .delimiter) natPredInit input output env values
        restore [] [] frames) =
    some (natPredCfg P (some .emitWidth) natPredInit input output env
      (.bit false :: values) restore [] [] frames) := by
  simp [natPredValueProg, natPredCfg, natPredStacks, natPredInit, compile,
    vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_emitWidth_cons {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (tok : VTok) (input output : List Bool)
    (env values source : List VTok) (frames : List (FrameTok P)) :
    (compile (natPredValueProg P)).step
      (natPredCfg P (some .emitWidth) natPredInit input output env values
        (tok :: source) [] [] frames) =
    some (natPredCfg P (some .emitWidth) natPredInit input output env
      (.bit true :: values) source [] [] frames) := by
  cases tok <;>
    simp [natPredValueProg, natPredCfg, natPredStacks, natPredInit, compile,
      vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext key <;> cases key <;> rfl

private theorem step_emitWidth_nil {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List VTok)
    (frames : List (FrameTok P)) :
    (compile (natPredValueProg P)).step
      (natPredCfg P (some .emitWidth) natPredInit input output env values
        [] [] [] frames) =
    some (natPredCfg P none natPredInit input output env
      (.natOpen :: values) [] [] [] frames) := by
  simp [natPredValueProg, natPredCfg, natPredStacks, natPredInit, compile,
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
    natPredRunFrom P
      (natPredCfg P (some .width) (predScanVar true true) input output env
        (List.replicate count (.bit true) ++ tail) restore copy depth frames)
      count =
    some (natPredCfg P (some .width) (predScanVar true true) input output env
      tail (List.replicate count (.bit true) ++ restore) copy
      (List.replicate count () ++ depth) frames) := by
  induction count generalizing restore depth with
  | zero => simp [natPredRunFrom, natPredCfg]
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
    natPredRunFrom P
      (natPredCfg P (some .emitPayload) natPredInit input output env values
        restore source [] frames) source.length =
    some (natPredCfg P (some .emitPayload) natPredInit input output env
      (source.reverse ++ values) restore [] [] frames) := by
  induction source generalizing values with
  | nil => simp [natPredRunFrom, natPredCfg]
  | cons tok source ih =>
      rw [List.length_cons, show source.length + 1 = 1 + source.length by omega]
      apply runFrom_add
      · exact runFrom_one (step_emitPayload_cons P tok input output env
          values restore source frames)
      · simpa [List.reverse_cons, List.append_assoc] using ih (tok :: values)

private theorem emitWidth_all {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (source : List VTok) (input output : List Bool)
    (env values : List VTok) (frames : List (FrameTok P)) :
    natPredRunFrom P
      (natPredCfg P (some .emitWidth) natPredInit input output env values
        source [] [] frames) source.length =
    some (natPredCfg P (some .emitWidth) natPredInit input output env
      (List.replicate source.length (.bit true) ++ values) [] [] [] frames) := by
  induction source generalizing values with
  | nil => simp [natPredRunFrom, natPredCfg]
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
    natPredRunFrom P
      (natPredCfg P (some .payload) (predScanVar many carry) input output env
        (bits.map VTok.bit ++ .bit last :: tail) restore copy
        (List.replicate (bits.length + 1) ()) frames)
      bits.length =
    some (natPredCfg P (some .payload)
      (predScanVar many (borrowPayload carry bits).1) input output env
      (.bit last :: tail) restore
      (((borrowPayload carry bits).2.map VTok.bit).reverse ++ copy)
      [()] frames) := by
  induction bits generalizing carry copy with
  | nil =>
      cases carry <;> simp [natPredRunFrom, natPredCfg, borrowPayload]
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
            ih (borrowBit carry bit) (.bit (predOutBit carry bit) :: copy)
        rw [List.replicate_succ] at h
        cases carry <;> cases bit <;>
          simpa [borrowPayload, borrowBit, predOutBit, List.reverse_cons,
            List.append_assoc] using h

theorem pred_many_run_shape {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (d : Nat) (front : List Bool)
    (hfront : front.length = d + 1) (input output : List Bool)
    (env rest : List VTok) (frames : List (FrameTok P)) :
    let middle := borrowPayload true front
    let outBits := if middle.1 then middle.2 else middle.2 ++ [true]
    let outWidth := if middle.1 then d + 1 else d + 2
    let inputTokens : List VTok := .natOpen :: .bit true ::
      (List.replicate (d + 1) (.bit true) ++ .bit false ::
        ((front ++ [true]).map VTok.bit ++ [.close]))
    let outputTokens : List VTok := .natOpen ::
      (List.replicate outWidth (.bit true) ++ .bit false ::
        (outBits.map VTok.bit ++ [.close]))
    natPredRunFrom P
      (natPredCfg P (some .outer) natPredInit input output env
        (inputTokens ++ rest) [] [] [] frames)
      (inputTokens.length + outputTokens.length + if middle.1 then 2 else 0) =
    some (natPredCfg P none natPredInit input output env
      (outputTokens ++ rest) [] [] [] frames) := by
  dsimp only
  let middle := borrowPayload true front
  let widthRestore : List VTok :=
    List.replicate d (.bit true) ++ [.bit true, .bit true]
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
  have h0' := by
    simpa only [List.replicate_succ, List.append_assoc] using h0
  have h1' := by
    simpa only [List.replicate_succ, List.append_assoc] using h1
  have h2' := by simpa only [List.append_assoc] using h2
  have hwidth := runFrom_add
    (runFrom_add (runFrom_add h0' h1') h2') hw
  have hdepth : List.replicate d () ++ [(), ()] =
      List.replicate (d + 2) () := by
    rw [List.replicate_add]
    rfl
  rw [hdepth] at hwidth
  have hscan := runFrom_add hwidth (by
    simpa only [widthRestore, List.cons_append, List.append_assoc] using hd)
  rw [← hdepth] at hscan
  simp only [List.nil_append] at hscan
  have hmap :
      (front ++ [true]).map VTok.bit ++ .close :: rest =
        front.map VTok.bit ++ .bit true :: .close :: rest := by
    simp [List.map_append, List.append_assoc]
  rw [hmap] at hscan
  have hp' := by
    simpa [widthRestore, hfront, List.replicate_add, List.map_append,
      List.append_assoc] using hp
  have hthrough := runFrom_add (runFrom_add hscan hp') (by
    simpa [middle, List.append_assoc] using hl)
  cases hm : middle.1 with
  | false =>
      have hc := runFrom_one (step_close_normal P true true true (Or.inr rfl)
        input output env rest widthRestore
        (.bit true :: (middle.2.map VTok.bit).reverse) frames)
      have hall := runFrom_add hthrough (by
        simpa [middle, hm, borrowBit, predOutBit, List.append_assoc] using hc)
      have he := emitPayload_all P
        (.bit true :: (middle.2.map VTok.bit).reverse) input output env
        (.close :: rest) widthRestore frames
      have hn := runFrom_one (step_emitPayload_nil P input output env
        ((middle.2 ++ [true]).map VTok.bit ++ .close :: rest)
        widthRestore frames)
      have hd' := runFrom_one (step_delimiter P input output env
        ((middle.2 ++ [true]).map VTok.bit ++ .close :: rest)
        widthRestore frames)
      have hw' := emitWidth_all P widthRestore input output env
        (.bit false :: (middle.2 ++ [true]).map VTok.bit ++ .close :: rest)
        frames
      have hh := runFrom_one (step_emitWidth_nil P input output env
        (List.replicate widthRestore.length (.bit true) ++ .bit false ::
          (middle.2 ++ [true]).map VTok.bit ++ .close :: rest) frames)
      simp [List.map_append, List.append_assoc] at he hn hd' hw' hh
      have total := runFrom_add (runFrom_add (runFrom_add
        (runFrom_add (runFrom_add hall he) hn) hd') hw') hh
      convert total using 1 <;>
        simp [middle, widthRestore, hfront, borrowPayload_length,
          List.map_append, List.append_assoc, List.replicate_add,
          replicate_cons_self]
      congr 1
      omega
  | true =>
      let vclose : NatPredValueVar :=
        { lastVar true false true false with tok := some .close, present := true }
      have hc := runFrom_one (step_close_shrink P input output env rest
        widthRestore (.bit false :: (middle.2.map VTok.bit).reverse) frames)
      have hall := runFrom_add hthrough (by
        simpa [middle, hm, borrowBit, predOutBit, vclose,
          List.append_assoc] using hc)
      have hsp := runFrom_one (step_shrinkPayload P vclose input output env rest
        widthRestore (middle.2.map VTok.bit).reverse frames)
      let reduced : List VTok := List.replicate (d + 1) (.bit true)
      have hrestore : widthRestore = .bit true :: reduced := by
        simp [widthRestore, reduced, List.replicate_succ,
          replicate_cons_self]
      have hsw := runFrom_one (step_shrinkWidth P vclose input output env rest
        reduced (middle.2.map VTok.bit).reverse frames)
      have hpop := runFrom_add hall hsp
      rw [hrestore] at hpop
      have hclean := runFrom_add hpop hsw
      have he := emitPayload_all P (middle.2.map VTok.bit).reverse
        input output env (.close :: rest) reduced frames
      have he' := by simpa using he
      have hn := runFrom_one (step_emitPayload_nil P input output env
        (middle.2.map VTok.bit ++ .close :: rest) reduced frames)
      have hd' := runFrom_one (step_delimiter P input output env
        (middle.2.map VTok.bit ++ .close :: rest) reduced frames)
      have hw' := emitWidth_all P reduced input output env
        (.bit false :: middle.2.map VTok.bit ++ .close :: rest) frames
      have hh := runFrom_one (step_emitWidth_nil P input output env
        (List.replicate reduced.length (.bit true) ++ .bit false ::
          middle.2.map VTok.bit ++ .close :: rest) frames)
      have hh' := by simpa [List.append_assoc] using hh
      have total := runFrom_add (runFrom_add (runFrom_add
        (runFrom_add (runFrom_add hclean he') hn) hd') hw') hh'
      convert total using 1 <;>
        simp [middle, reduced, hfront,
          borrowPayload_length, List.map_append, List.append_assoc,
          List.replicate_add, replicate_cons_self]
      congr 1
      omega

theorem pred_one_run_shape {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env rest : List VTok)
    (frames : List (FrameTok P)) :
    natPredRunFrom P (natPredCfg P (some .outer) natPredInit input output env
      ([.natOpen, .bit true, .bit false, .bit true, .close] ++ rest)
      [] [] [] frames) 10 =
    some (natPredCfg P none natPredInit input output env
      ([.natOpen, .bit true, .bit false, .bit false, .close] ++ rest)
      [] [] [] frames) := by
  have h0 := runFrom_one (step_outer P input output env
    ([.bit true, .bit false, .bit true, .close] ++ rest) [] [] [] frames)
  have h1 := runFrom_one (step_firstWidth P input output env
    ([.bit false, .bit true, .close] ++ rest) [] [] [] frames)
  have hd := runFrom_one (step_width_false P false true input output env
    ([.bit true, .close] ++ rest) [.bit true] [] [()] frames)
  have hp := runFrom_one (step_payload_last P false true true (Or.inl rfl)
    input output env ([.close] ++ rest) [.bit true] [] frames)
  have hc := runFrom_one (step_close_normal P false true false (Or.inl rfl)
    input output env rest [.bit true] [.bit false] frames)
  have he := emitPayload_all P [.bit false] input output env (.close :: rest)
    [.bit true] frames
  have hn := runFrom_one (step_emitPayload_nil P input output env
    ([.bit false, .close] ++ rest) [.bit true] frames)
  have hd' := runFrom_one (step_delimiter P input output env
    ([.bit false, .close] ++ rest) [.bit true] frames)
  have hw := emitWidth_all P [.bit true] input output env
    ([.bit false, .bit false, .close] ++ rest) frames
  have hh := runFrom_one (step_emitWidth_nil P input output env
    ([.bit true, .bit false, .bit false, .close] ++ rest) frames)
  simpa [predScanVar, natPredInit, lastVar, borrowBit, predOutBit,
    List.append_assoc] using runFrom_add (runFrom_add (runFrom_add
      (runFrom_add (runFrom_add (runFrom_add (runFrom_add
        (runFrom_add (runFrom_add h0 h1) hd) hp) hc) he) hn) hd') hw) hh

theorem pred_zero_reaches_fail {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env rest : List VTok)
    (frames : List (FrameTok P)) :
    ∃ cfg, natPredRunFrom P
      (natPredCfg P (some .outer) natPredInit input output env
        ([.natOpen, .bit true, .bit false, .bit false, .close] ++ rest)
        [] [] [] frames) 5 = some cfg ∧ cfg.l = some .fail := by
  have h0 := runFrom_one (step_outer P input output env
    ([.bit true, .bit false, .bit false, .close] ++ rest) [] [] [] frames)
  have h1 := runFrom_one (step_firstWidth P input output env
    ([.bit false, .bit false, .close] ++ rest) [] [] [] frames)
  have hd := runFrom_one (step_width_false P false true input output env
    ([.bit false, .close] ++ rest) [.bit true] [] [()] frames)
  have hp := runFrom_one (step_payload_last P false true false (Or.inl rfl)
    input output env ([.close] ++ rest) [.bit true] [] frames)
  have hc := runFrom_one (step_close_borrow P false false true input output env
    rest [.bit true] [.bit true] frames)
  have hall := runFrom_add (runFrom_add (runFrom_add (runFrom_add h0 h1) hd) hp) hc
  let cfg := natPredCfg P (some .fail)
    { lastVar false true false true with tok := some .close, present := true }
    input output env rest [.bit true] [.bit true] [] frames
  refine ⟨cfg, ?_, ?_⟩
  simpa [predScanVar, natPredInit, lastVar, borrowBit, predOutBit,
    cfg, List.append_assoc] using hall
  rfl

end RegisterAutomata.PSpace.Lang.Runtime
