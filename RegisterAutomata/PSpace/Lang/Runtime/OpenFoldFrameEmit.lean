import RegisterAutomata.PSpace.Lang.Runtime.OpenFoldFrameStages

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

private abbrev EmitCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (side : OpenFoldScratch) :=
  (compile (emitScratchProg P side)).Cfg

private def emitCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (side : OpenFoldScratch) (label : Option EmitScratchLabel)
    (input output : List Bool) (env values restore copy : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) : EmitCfg P side where
  l := label
  var := openFoldInit
  stk := openFoldStacks P input output env values restore copy depth frames

private theorem emitRestore_step_cons {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (tok : VTok) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (emitScratchProg P .restore)).step
      (emitCfg P .restore (some .emit) input output env values (tok :: restore)
        copy depth frames) =
    some (emitCfg P .restore (some .emit) input output env (tok :: values)
      restore copy depth frames) := by
  simp [emitScratchProg, emitCfg, openFoldStacks, openFoldInit, peekEmitScratch,
    popEmitScratch, compile, vmLayout, VMKey.Alphabet, Turing.TM2.step,
    Turing.TM2.stepAux, OpenFoldVar.payload]
  congr 3
  funext key
  cases key <;> rfl

private theorem emitRestore_step_nil {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env values copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (emitScratchProg P .restore)).step
      (emitCfg P .restore (some .emit) input output env values [] copy depth
        frames) =
    some (emitCfg P .restore none input output env values [] copy depth
      frames) := by
  simp [emitScratchProg, emitCfg, openFoldStacks, openFoldInit, peekEmitScratch,
    popEmitScratch, compile, vmLayout, VMKey.Alphabet, Turing.TM2.step,
    Turing.TM2.stepAux, OpenFoldVar.payload]
  rfl

private theorem emitCopy_step_cons {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (tok : VTok) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (emitScratchProg P .copy)).step
      (emitCfg P .copy (some .emit) input output env values restore
        (tok :: copy) depth frames) =
    some (emitCfg P .copy (some .emit) input output env (tok :: values)
      restore copy depth frames) := by
  simp [emitScratchProg, emitCfg, openFoldStacks, openFoldInit, peekEmitScratch,
    popEmitScratch, compile, vmLayout, VMKey.Alphabet, Turing.TM2.step,
    Turing.TM2.stepAux, OpenFoldVar.payload]
  congr 3
  funext key
  cases key <;> rfl

private theorem emitCopy_step_nil {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env values restore : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (emitScratchProg P .copy)).step
      (emitCfg P .copy (some .emit) input output env values restore [] depth
        frames) =
    some (emitCfg P .copy none input output env values restore [] depth
      frames) := by
  simp [emitScratchProg, emitCfg, openFoldStacks, openFoldInit, peekEmitScratch,
    popEmitScratch, compile, vmLayout, VMKey.Alphabet, Turing.TM2.step,
    Turing.TM2.stepAux, OpenFoldVar.payload]
  rfl

private def emitRun {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (side : OpenFoldScratch) (cfg : EmitCfg P side) (t : Nat) :
    Option (EmitCfg P side) :=
  (fun o => o.bind (compile (emitScratchProg P side)).step)^[t] (some cfg)

private theorem emitRun_one {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {side : OpenFoldScratch} {a b : EmitCfg P side}
    (h : (compile (emitScratchProg P side)).step a = some b) :
    emitRun P side a 1 = some b := by
  simpa [emitRun] using h

private theorem emitRun_add {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {side : OpenFoldScratch} {a b c : EmitCfg P side}
    {m n : Nat} (left : emitRun P side a m = some b)
    (right : emitRun P side b n = some c) :
    emitRun P side a (m + n) = some c := by
  rw [emitRun, Nat.add_comm, Function.iterate_add_apply]
  rw [show (fun o => o.bind (compile (emitScratchProg P side)).step)^[m] (some a) =
      some b by simpa [emitRun] using left]
  simpa [emitRun] using right

private theorem emitRestore_loop {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (toks : List VTok) (input output : List Bool)
    (env values copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    emitRun P .restore
      (emitCfg P .restore (some .emit) input output env values toks copy depth
        frames) toks.length =
    some (emitCfg P .restore (some .emit) input output env
      (toks.reverse ++ values) [] copy depth frames) := by
  induction toks generalizing values with
  | nil => simp [emitRun]
  | cons tok toks ih =>
      simp only [List.length_cons]
      rw [show toks.length + 1 = 1 + toks.length by omega]
      apply emitRun_add
      · exact emitRun_one (emitRestore_step_cons P tok input output env values
          toks copy depth frames)
      · simpa [List.reverse_cons, List.append_assoc] using ih (tok :: values)

private theorem emitCopy_loop {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (toks : List VTok) (input output : List Bool)
    (env values restore : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    emitRun P .copy
      (emitCfg P .copy (some .emit) input output env values restore toks depth
        frames) toks.length =
    some (emitCfg P .copy (some .emit) input output env
      (toks.reverse ++ values) restore [] depth frames) := by
  induction toks generalizing values with
  | nil => simp [emitRun]
  | cons tok toks ih =>
      simp only [List.length_cons]
      rw [show toks.length + 1 = 1 + toks.length by omega]
      apply emitRun_add
      · exact emitRun_one (emitCopy_step_cons P tok input output env values
          restore toks depth frames)
      · simpa [List.reverse_cons, List.append_assoc] using ih (tok :: values)

/-- Emitting the restore scratch tape reverses it onto `values`; one step per
token plus the halting step. -/
theorem emitScratchRestore_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (toks : List VTok) (input output : List Bool)
    (env values copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    machineRun (emitScratchProg P .restore)
      (openFoldStacks P input output env values toks copy depth frames)
      (toks.length + 1) =
    some (haltCfg (emitScratchProg P .restore)
      (openFoldStacks P input output env (toks.reverse ++ values) [] copy depth
        frames)) :=
  emitRun_add (emitRestore_loop P toks input output env values copy depth frames)
    (emitRun_one (emitRestore_step_nil P input output env (toks.reverse ++ values)
      copy depth frames))

theorem emitScratchCopy_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (toks : List VTok) (input output : List Bool)
    (env values restore : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    machineRun (emitScratchProg P .copy)
      (openFoldStacks P input output env values restore toks depth frames)
      (toks.length + 1) =
    some (haltCfg (emitScratchProg P .copy)
      (openFoldStacks P input output env (toks.reverse ++ values) restore [] depth
        frames)) :=
  emitRun_add (emitCopy_loop P toks input output env values restore depth frames)
    (emitRun_one (emitCopy_step_nil P input output env (toks.reverse ++ values)
      restore depth frames))

end RegisterAutomata.PSpace.Lang.Runtime
