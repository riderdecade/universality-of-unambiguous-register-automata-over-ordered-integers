import RegisterAutomata.PSpace.Lang.Runtime.NatValueClassify
import RegisterAutomata.PSpace.Lang.Runtime.NatPayloadFacts
import RegisterAutomata.PSpace.Machine.StmtSpace

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

private theorem runFrom_one {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {a b : ClassifyCfg P}
    (h : (compile (natValueClassifyProg P)).step a = some b) :
    classifyRunFrom P a 1 = some b := by
  simpa [classifyRunFrom] using h

private theorem runFrom_add {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {a b c : ClassifyCfg P} {m n : Nat}
    (left : classifyRunFrom P a m = some b)
    (right : classifyRunFrom P b n = some c) :
    classifyRunFrom P a (m + n) = some c := by
  rw [classifyRunFrom, Nat.add_comm, Function.iterate_add_apply]
  rw [show (fun current => current.bind
      (compile (natValueClassifyProg P)).step)^[m] (some a) = some b by
    simpa [classifyRunFrom] using left]
  simpa [classifyRunFrom] using right

def scanVar (many : Bool) (result : NatClass) : NatValueClassifyVar :=
  { classifyInit with manyWidth := many, result := result }

private theorem step_outer {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env tail copy : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) :
    (compile (natValueClassifyProg P)).step
      (classifyCfg P (some .outer) classifyInit input output env
        (.natOpen :: tail) copy depth frames) =
    some (classifyCfg P (some .firstWidth) classifyInit input output env
      tail (.natOpen :: copy) depth frames) := by
  simp [natValueClassifyProg, classifyCfg, classifyStacks, classifyInit,
    NatValueClassifyVar.isNatOpen, compile, vmLayout, VMKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_firstWidth {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env tail copy : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) :
    (compile (natValueClassifyProg P)).step
      (classifyCfg P (some .firstWidth) classifyInit input output env
        (.bit true :: tail) copy depth frames) =
    some (classifyCfg P (some .width) classifyInit input output env
      tail (.bit true :: copy) (() :: depth) frames) := by
  simp [natValueClassifyProg, classifyCfg, classifyStacks, classifyInit,
    NatValueClassifyVar.isTrue, compile, vmLayout, VMKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_width_true {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (many : Bool) (result : NatClass)
    (input output : List Bool) (env tail copy : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) :
    (compile (natValueClassifyProg P)).step
      (classifyCfg P (some .width) (scanVar many result) input output env
        (.bit true :: tail) copy depth frames) =
    some (classifyCfg P (some .width) (scanVar true .many) input output env
      tail (.bit true :: copy) (() :: depth) frames) := by
  simp [natValueClassifyProg, classifyCfg, classifyStacks, classifyInit, scanVar,
    NatValueClassifyVar.isTrue, compile, vmLayout, VMKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_width_false {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (many : Bool) (result : NatClass)
    (input output : List Bool) (env tail copy : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) :
    (compile (natValueClassifyProg P)).step
      (classifyCfg P (some .width) (scanVar many result) input output env
        (.bit false :: tail) copy depth frames) =
    some (classifyCfg P (some .payload) (scanVar many .many) input output env
      tail (.bit false :: copy) depth frames) := by
  simp [natValueClassifyProg, classifyCfg, classifyStacks, classifyInit, scanVar,
    NatValueClassifyVar.isTrue, NatValueClassifyVar.isFalse, compile, vmLayout,
    VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private def payloadClass (many bit : Bool) : NatClass :=
  if many then .many else if bit then .one else .zero

private theorem step_payload_more {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (many bit : Bool) (result : NatClass)
    (input output : List Bool) (env tail copy : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) :
    (compile (natValueClassifyProg P)).step
      (classifyCfg P (some .payload) (scanVar many result) input output env
        (.bit bit :: tail) copy (() :: () :: depth) frames) =
    some (classifyCfg P (some .payload) (scanVar many (payloadClass many bit))
      input output env tail (.bit bit :: copy) (() :: depth) frames) := by
  cases bit <;> cases many <;>
    simp [natValueClassifyProg, classifyCfg, classifyStacks, classifyInit, scanVar,
      payloadClass, NatValueClassifyVar.isBit, NatValueClassifyVar.payloadResult,
      compile, vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext key <;> cases key <;> rfl

private theorem step_payload_last {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (many bit : Bool) (result : NatClass)
    (valid : many = false ∨ bit = true)
    (input output : List Bool) (env tail copy : List VTok)
    (frames : List (FrameTok P)) :
    (compile (natValueClassifyProg P)).step
      (classifyCfg P (some .payload) (scanVar many result) input output env
        (.bit bit :: tail) copy [()] frames) =
    some (classifyCfg P (some .close) (scanVar many (payloadClass many bit))
      input output env tail (.bit bit :: copy) [] frames) := by
  cases many <;> cases bit <;> simp_all <;>
    simp [natValueClassifyProg, classifyCfg, classifyStacks, classifyInit, scanVar,
      payloadClass, NatValueClassifyVar.isBit, NatValueClassifyVar.payloadResult,
      NatValueClassifyVar.validLast, NatValueClassifyVar.isTrue, compile, vmLayout,
      VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext key <;> cases key <;> rfl

private theorem step_close {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (many : Bool) (result : NatClass)
    (input output : List Bool) (env tail copy : List VTok)
    (frames : List (FrameTok P)) :
    (compile (natValueClassifyProg P)).step
      (classifyCfg P (some .close) (scanVar many result) input output env
        (.close :: tail) copy [] frames) =
    some (classifyCfg P (some .restore) (scanVar many result) input output env
      tail (.close :: copy) [] frames) := by
  cases many <;> cases result <;>
    simp [natValueClassifyProg, classifyCfg, classifyStacks, classifyInit, scanVar,
      NatValueClassifyVar.isClose, compile, vmLayout, VMKey.Alphabet,
      Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext key <;> cases key <;> rfl

private theorem step_restore_cons {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (many : Bool) (result : NatClass) (tok : VTok)
    (input output : List Bool) (env values copy : List VTok)
    (frames : List (FrameTok P)) :
    (compile (natValueClassifyProg P)).step
      (classifyCfg P (some .restore) (scanVar many result) input output env
        values (tok :: copy) [] frames) =
    some (classifyCfg P (some .restore) (scanVar many result) input output env
      (tok :: values) copy [] frames) := by
  cases many <;> cases result <;> cases tok <;>
    simp [natValueClassifyProg, classifyCfg, classifyStacks, classifyInit, scanVar,
      compile, vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext key <;> cases key <;> rfl

private theorem step_restore_nil {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (many : Bool) (result : NatClass)
    (input output : List Bool) (env values : List VTok)
    (frames : List (FrameTok P)) :
    (compile (natValueClassifyProg P)).step
      (classifyCfg P (some .restore) (scanVar many result) input output env
        values [] [] frames) =
    some (classifyCfg P none (scanVar many result) input output env
      values [] [] frames) := by
  cases many <;> cases result <;>
    simp [natValueClassifyProg, classifyCfg, classifyStacks, classifyInit, scanVar,
      compile, vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux] <;>
    rfl

private theorem replicate_append_self {α : Type} (a : α) (count : Nat) :
    List.replicate count a ++ [a] = a :: List.replicate count a := by
  induction count with
  | zero => rfl
  | succ count ih => simp [List.replicate_succ, ih]

private theorem replicate_cons_self {α : Type} (a : α) (count : Nat)
    (tail : List α) :
    List.replicate count a ++ a :: tail =
      a :: (List.replicate count a ++ tail) := by
  rw [show a :: tail = [a] ++ tail by rfl, ← List.append_assoc,
    replicate_append_self]
  rfl

private theorem width_trues_many {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (count : Nat) (input output : List Bool)
    (env tail copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    classifyRunFrom P
      (classifyCfg P (some .width) (scanVar true .many) input output env
        (List.replicate count (.bit true) ++ tail) copy depth frames)
      count =
    some (classifyCfg P (some .width) (scanVar true .many) input output env
      tail (List.replicate count (.bit true) ++ copy)
      (List.replicate count () ++ depth) frames) := by
  induction count generalizing copy depth with
  | zero => simp [classifyRunFrom, classifyCfg]
  | succ count ih =>
      rw [List.replicate_succ, List.cons_append,
        show count + 1 = 1 + count by omega]
      apply runFrom_add
      · exact runFrom_one (step_width_true P true .many input output env
          (List.replicate count (.bit true) ++ tail) copy depth frames)
      · have hdepth : List.replicate (1 + count) () ++ depth =
            () :: (List.replicate count () ++ depth) := by
          rw [show 1 + count = count + 1 by omega, List.replicate_succ]
          rfl
        rw [hdepth]
        simpa [List.replicate_succ, List.append_assoc,
          replicate_append_self, replicate_cons_self] using
          ih (.bit true :: copy) (() :: depth)

private theorem payload_more_many {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (bits : List Bool) (last : Bool)
    (input output : List Bool) (env tail copy : List VTok)
    (frames : List (FrameTok P)) :
    classifyRunFrom P
      (classifyCfg P (some .payload) (scanVar true .many) input output env
        (bits.map VTok.bit ++ .bit last :: tail) copy
        (List.replicate (bits.length + 1) ()) frames)
      bits.length =
    some (classifyCfg P (some .payload) (scanVar true .many) input output env
      (.bit last :: tail) ((bits.map VTok.bit).reverse ++ copy) [()] frames) := by
  induction bits generalizing copy with
  | nil => simp [classifyRunFrom, classifyCfg]
  | cons bit bits ih =>
      rw [List.map_cons, List.cons_append, List.length_cons,
        show bits.length + 1 + 1 = (bits.length + 1) + 1 by omega,
        show bits.length + 1 = 1 + bits.length by omega]
      apply runFrom_add
      · have hdepth :
            List.replicate (1 + bits.length + 1) () =
              () :: () :: List.replicate bits.length () := by
          rw [show 1 + bits.length + 1 = (bits.length + 2) by omega]
          simp [List.replicate_succ]
        rw [hdepth]
        exact runFrom_one (step_payload_more P true bit .many input output env
          (bits.map VTok.bit ++ .bit last :: tail) copy
          (List.replicate bits.length ()) frames)
      · simpa [List.reverse_cons, List.append_assoc, payloadClass,
          List.replicate_succ] using ih (.bit bit :: copy)

private theorem restore_all {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (many : Bool) (result : NatClass) (source : List VTok)
    (input output : List Bool) (env values : List VTok)
    (frames : List (FrameTok P)) :
    classifyRunFrom P
      (classifyCfg P (some .restore) (scanVar many result) input output env
        values source [] frames)
      source.length =
    some (classifyCfg P (some .restore) (scanVar many result) input output env
      (source.reverse ++ values) [] [] frames) := by
  induction source generalizing values with
  | nil => simp [classifyRunFrom, classifyCfg]
  | cons tok source ih =>
      rw [List.length_cons, show source.length + 1 = 1 + source.length by omega]
      apply runFrom_add
      · exact runFrom_one (step_restore_cons P many result tok input output env
          values source frames)
      · simpa [List.reverse_cons, List.append_assoc] using ih (tok :: values)

private theorem classify_small_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (bit : Bool) (result : NatClass)
    (hresult : payloadClass false bit = result)
    (input output : List Bool) (env rest : List VTok)
    (frames : List (FrameTok P)) :
    classifyRunFrom P
      (classifyCfg P (some .outer) classifyInit input output env
        ([.natOpen, .bit true, .bit false, .bit bit, .close] ++ rest)
        [] [] frames)
      11 =
    some (classifyCfg P none (scanVar false result) input output env
      ([.natOpen, .bit true, .bit false, .bit bit, .close] ++ rest)
      [] [] frames) := by
  have h0 := runFrom_one (step_outer P input output env
    ([.bit true, .bit false, .bit bit, .close] ++ rest) [] [] frames)
  have h1 := runFrom_one (step_firstWidth P input output env
    ([.bit false, .bit bit, .close] ++ rest) [.natOpen] [] frames)
  have h2 := runFrom_one (step_width_false P false .many input output env
    ([.bit bit, .close] ++ rest) [.bit true, .natOpen] [()] frames)
  have h3 := runFrom_one (step_payload_last P false bit .many (Or.inl rfl)
    input output env ([.close] ++ rest) [.bit false, .bit true, .natOpen] frames)
  have h4 := runFrom_one (step_close P false (payloadClass false bit)
    input output env rest
    [.bit bit, .bit false, .bit true, .natOpen] frames)
  have hr := restore_all P false (payloadClass false bit)
    [.close, .bit bit, .bit false, .bit true, .natOpen]
    input output env rest frames
  have hh := runFrom_one (step_restore_nil P false (payloadClass false bit)
    input output env
    ([.natOpen, .bit true, .bit false, .bit bit, .close] ++ rest) frames)
  have h01 := runFrom_add h0 h1
  have h012 := runFrom_add h01 h2
  have h0123 := runFrom_add h012 h3
  have h01234 := runFrom_add h0123 h4
  have hscanRestore := runFrom_add h01234 hr
  have hall := runFrom_add hscanRestore hh
  subst result
  simpa [List.append_assoc] using hall

private theorem classify_many_run_shape {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (k : Nat) (front : List Bool)
    (hfront : front.length = k + 1)
    (input output : List Bool) (env rest : List VTok)
    (frames : List (FrameTok P)) :
    let tokens : List VTok :=
      .natOpen :: .bit true ::
        (List.replicate (k + 1) (.bit true) ++ .bit false ::
          (front.map VTok.bit ++ [.bit true, .close]))
    classifyRunFrom P
      (classifyCfg P (some .outer) classifyInit input output env
        (tokens ++ rest) [] [] frames)
      (2 * tokens.length + 1) =
    some (classifyCfg P none (scanVar true .many) input output env
      (tokens ++ rest) [] [] frames) := by
  dsimp only
  let afterDelimiter : List VTok :=
    front.map VTok.bit ++ .bit true :: .close :: rest
  let afterWidth : List VTok := .bit false :: afterDelimiter
  let widthCopy : List VTok :=
    List.replicate k (.bit true) ++ [.bit true, .bit true, .natOpen]
  let delimiterCopy : List VTok := .bit false :: widthCopy
  let payloadCopy : List VTok := (front.map VTok.bit).reverse ++ delimiterCopy
  have h0 := runFrom_one (step_outer P input output env
    (.bit true :: (List.replicate (k + 1) (.bit true) ++ afterWidth))
    [] [] frames)
  have h1 := runFrom_one (step_firstWidth P input output env
    (List.replicate (k + 1) (.bit true) ++ afterWidth) [.natOpen] [] frames)
  have h2 := runFrom_one (step_width_true P false .many input output env
    (List.replicate k (.bit true) ++ afterWidth)
    [.bit true, .natOpen] [()] frames)
  have hw := width_trues_many P k input output env afterWidth
    [.bit true, .bit true, .natOpen] [(), ()] frames
  have hd := runFrom_one (step_width_false P true .many input output env
    afterDelimiter widthCopy (List.replicate (k + 2) ()) frames)
  have hp := payload_more_many P front true input output env
    (.close :: rest) delimiterCopy frames
  have hl := runFrom_one (step_payload_last P true true .many (Or.inr rfl)
    input output env (.close :: rest) payloadCopy frames)
  have hc := runFrom_one (step_close P true .many input output env rest
    (.bit true :: payloadCopy) frames)
  let tokens : List VTok :=
    .natOpen :: .bit true ::
      (List.replicate (k + 1) (.bit true) ++ .bit false ::
        (front.map VTok.bit ++ [.bit true, .close]))
  have hr := restore_all P true .many tokens.reverse input output env rest frames
  have hh := runFrom_one (step_restore_nil P true .many input output env
    (tokens ++ rest) frames)
  have hwidth := runFrom_add (runFrom_add (runFrom_add h0 h1) h2) hw
  have hwidthDelimiter := runFrom_add hwidth (by
    simpa [afterWidth, widthCopy, List.replicate_add] using hd)
  have hp' := by
    simpa [afterDelimiter, delimiterCopy, hfront, List.replicate_add,
      List.append_assoc] using hp
  have hpayload := runFrom_add hwidthDelimiter hp'
  have hl' := by
    simpa [payloadCopy, delimiterCopy, afterDelimiter, List.append_assoc] using hl
  have hlast := runFrom_add hpayload hl'
  have hc' := by
    simpa [payloadCopy, delimiterCopy, afterDelimiter, List.append_assoc] using hc
  have hall := runFrom_add hlast hc'
  have hcopy : .close :: .bit true :: payloadCopy = tokens.reverse := by
    simp [tokens, payloadCopy, delimiterCopy, widthCopy,
      List.reverse_append, List.replicate_succ, List.append_assoc,
      replicate_cons_self]
  rw [hcopy] at hall
  simp only [List.reverse_reverse] at hr
  have hall' := runFrom_add (runFrom_add hall hr) hh
  have htime :
      3 + k + 1 + (k + 1) + 1 + 1 +
          (k + 1 + (k + 1 + 1 + 1 + 1) + 1 + 1) + 1 =
        2 * (k + (k + 1 + 2 + 1) + 1 + 1 + 1) + 1 := by
    omega
  simpa [tokens, afterWidth, afterDelimiter, widthCopy, delimiterCopy,
    payloadCopy, hfront, List.replicate_succ, List.append_assoc,
    List.reverse_append, replicate_cons_self, htime] using hall'

private theorem classify_start_boundary {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (n : Nat) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    startCfg (natValueClassifyProg P)
        (vmBoundaryStacks P input output env (.nat n :: rest) frames) =
      classifyCfg P (some .outer) classifyInit input output
        (encodeValues env) (encodeV (.nat n) ++ encodeValues rest) [] []
        (encodeFrames P frames) := by
  congr 3

private theorem classify_success_boundary {F : Type}
    [Fintype F] [DecidableEq F]
    (P : Program F) (result : NatClass) (n : Nat) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    natValueClassifySuccessCfg P result
        (vmBoundaryStacks P input output env (.nat n :: rest) frames) =
      classifyCfg P none (scanVar (decide (result = .many)) result)
        input output (encodeValues env)
        (encodeV (.nat n) ++ encodeValues rest) [] []
        (encodeFrames P frames) := by
  congr 3

theorem natValueClassify_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (n : Nat) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    machineRun (natValueClassifyProg P)
      (vmBoundaryStacks P input output env (.nat n :: rest) frames)
      (natValueClassifyTime n) =
    some (natValueClassifySuccessCfg P (natClassOf n)
      (vmBoundaryStacks P input output env (.nat n :: rest) frames)) := by
  change classifyRunFrom P
      (startCfg (natValueClassifyProg P)
        (vmBoundaryStacks P input output env (.nat n :: rest) frames))
      (natValueClassifyTime n) = _
  rw [classify_start_boundary, classify_success_boundary]
  cases n with
  | zero =>
      have h := classify_small_run P false .zero rfl input output
        (encodeValues env) (encodeValues rest) (encodeFrames P frames)
      simpa [natValueClassifyTime, natClassOf, scanVar, classifyInit, encodeV,
        encodeNatPayload,
        RegisterAutomata.BinaryCodec.writeNat, RegisterAutomata.BinaryCodec.payload,
        width_zero] using h
  | succ n =>
      cases n with
      | zero =>
          have h := classify_small_run P true .one rfl input output
            (encodeValues env) (encodeValues rest) (encodeFrames P frames)
          simpa [natValueClassifyTime, natClassOf, scanVar, classifyInit, encodeV,
            encodeNatPayload, RegisterAutomata.BinaryCodec.writeNat,
            RegisterAutomata.BinaryCodec.payload, width_one] using h
      | succ k =>
          let value := k + 2
          have hvalue : Nat.succ (Nat.succ k) = value := by simp [value]
          have hwidth : 2 ≤ RegisterAutomata.BinaryBudget.width value :=
            width_at_least_two (by simp [value])
          obtain ⟨d, hd⟩ : ∃ d, RegisterAutomata.BinaryBudget.width value = d + 2 := by
            exact ⟨RegisterAutomata.BinaryBudget.width value - 2, by omega⟩
          obtain ⟨front, hpayload⟩ :=
            canonical_payload_eq_front_true (n := value) (by simp [value])
          have hfront : front.length = d + 1 := by
            have hlen := RegisterAutomata.BinaryCodec.payload_length
              (RegisterAutomata.BinaryBudget.width value) value
            rw [hpayload, List.length_append] at hlen
            simp only [List.length_cons, List.length_nil, zero_add] at hlen
            omega
          have hpayload' :
              RegisterAutomata.BinaryCodec.payload (d + 2) value = front ++ [true] := by
            rw [← hd]
            exact hpayload
          have h := classify_many_run_shape P d front hfront input output
            (encodeValues env) (encodeValues rest) (encodeFrames P frames)
          subst value
          simpa [natValueClassifyTime, natClassOf, scanVar, classifyInit, encodeV,
            encodeNatPayload, RegisterAutomata.BinaryCodec.writeNat, hd, hpayload',
            hfront, List.replicate_succ, List.map_append,
            List.append_assoc] using h

theorem natValueClassify_after_halt {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (n : Nat) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    machineRun (natValueClassifyProg P)
      (vmBoundaryStacks P input output env (.nat n :: rest) frames)
      (natValueClassifyTime n + 1) = none := by
  rw [machineRun_succ,
    natValueClassify_run P n rest env input output frames]
  rfl

/-- Dynamic-result analogue of `Exec`: exact classification endpoint plus a
uniform bound for every live configuration. -/
def NatValueClassifyExec {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (initial final : Stacks (vmLayout P))
    (result : NatClass) (time space : Nat) : Prop :=
  machineRun (natValueClassifyProg P) initial time =
      some (natValueClassifySuccessCfg P result final) ∧
    ∀ elapsed cfg, machineRun (natValueClassifyProg P) initial elapsed = some cfg →
      total (vmLayout P) cfg.stk ≤ space

theorem natValueClassify_exec {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (n : Nat) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    NatValueClassifyExec P
      (vmBoundaryStacks P input output env (.nat n :: rest) frames)
      (vmBoundaryStacks P input output env (.nat n :: rest) frames)
      (natClassOf n) (natValueClassifyTime n)
      (total (vmLayout P)
          (vmBoundaryStacks P input output env (.nat n :: rest) frames) +
        natValueClassifyTime n * (natValueClassifyProg P).pushBound) := by
  constructor
  · exact natValueClassify_run P n rest env input output frames
  · intro elapsed cfg live
    have helapsed : elapsed ≤ natValueClassifyTime n := by
      by_contra hnot
      have hlate : natValueClassifyTime n + 1 ≤ elapsed := by omega
      have hnone := machineRun_none_of_le (natValueClassifyProg P)
        (vmBoundaryStacks P input output env (.nat n :: rest) frames)
        (natValueClassify_after_halt P n rest env input output frames) hlate
      rw [live] at hnone
      contradiction
    have htotal := machineRun_total_le (natValueClassifyProg P)
      (vmBoundaryStacks P input output env (.nat n :: rest) frames)
      elapsed cfg live
    exact htotal.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right (natValueClassifyProg P).pushBound helapsed) _)

end RegisterAutomata.PSpace.Lang.Runtime
