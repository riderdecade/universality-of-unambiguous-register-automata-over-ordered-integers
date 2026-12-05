import RegisterAutomata.PSpace.Machine.ConsumeLoop
import RegisterAutomata.PSpace.Lang.Runtime.FoldFrameBuild
import RegisterAutomata.PSpace.Lang.Runtime.PushLit
import RegisterAutomata.PSpace.Lang.Runtime.MoveValueToEnv
import RegisterAutomata.PSpace.Lang.Runtime.VMLayoutLift

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

theorem foldl_cons_reverse {α : Type} (l acc : List α) :
    l.foldl (fun b a => a :: b) acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih => simp [ih, List.reverse_cons, List.append_assoc]

/-! ### Lifted literal push -/

def pushLitVMProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (v : V) : Prog (vmLayout P) :=
  liftDataProg P (pushLitProg v)

theorem pushLitVM_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (v : V) (values env : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (pushLitVMProg P v)
      (vmBoundaryStacks P input output env values frames)
      ((encodeV v).length + 1) =
    some (haltCfg (pushLitVMProg P v)
      (vmBoundaryStacks P input output env (v :: values) frames)) := by
  have lifted := liftDataProg_exec P (pushLitProg_exec v input output env values)
    (frames := encodeFrames P frames)
  rw [moveValueToEnv_embed_boundary P input output env values frames,
    moveValueToEnv_embed_boundary P input output env (v :: values) frames]
    at lifted
  exact lifted.1

/-! ### Environment onto the restore tape -/

def envToScratchProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := EmitScratchLabel
  Var := OpenFoldVar
  main := .emit
  initial := openFoldInit
  code
    | .emit =>
        .peek .env (fun _ tok =>
          ⟨match tok with | some value => .payload value | none => .none,
            tok.isSome⟩)
          (.branch (fun var => var.present)
            (.pop .env (fun var _ => var)
              (.push .restore OpenFoldVar.payload
                (.load (fun _ => openFoldInit) (.goto fun _ => .emit))))
            (.load (fun _ => openFoldInit) .halt))

private def esCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (label : Option EmitScratchLabel) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) : (compile (envToScratchProg P)).Cfg where
  l := label
  var := openFoldInit
  stk := openFoldStacks P input output env values restore copy depth frames

private def esSystem {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (values copy : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) :
    ConsumeSystem (compile (envToScratchProg P)).Cfg VTok (List VTok) where
  step := (compile (envToScratchProg P)).step
  cfgAt l acc := esCfg P (some .emit) input output l values acc copy depth frames
  push a acc := a :: acc
  doneCfg acc := esCfg P none input output [] values acc copy depth frames
  cons a l acc := by
    simp [envToScratchProg, esCfg, openFoldStacks, openFoldInit, compile,
      vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux,
      OpenFoldVar.payload]
    congr 3
    funext key
    cases key <;> rfl
  nil acc := by
    simp [envToScratchProg, esCfg, openFoldStacks, openFoldInit, compile,
      vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux,
      OpenFoldVar.payload]
    rfl

/-- Moving the whole environment onto the restore tape reverses it there. -/
theorem envToScratch_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (envToks : List VTok) (input output : List Bool)
    (values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    machineRun (envToScratchProg P)
      (openFoldStacks P input output envToks values restore copy depth frames)
      (envToks.length + 1) =
    some (haltCfg (envToScratchProg P)
      (openFoldStacks P input output [] values (envToks.reverse ++ restore) copy
        depth frames)) := by
  have h := (esSystem P input output values copy depth frames).run_all envToks
    restore
  simp only [esSystem, foldl_cons_reverse] at h
  exact h

theorem foldl_dup {α β : Type} (g : α → β) (l : List α) (e : List α)
    (f : List β) :
    l.foldl (fun (p : List α × List β) a => (a :: p.1, g a :: p.2)) (e, f) =
      (l.reverse ++ e, l.reverse.map g ++ f) := by
  induction l generalizing e f with
  | nil => rfl
  | cons a l ih => simp [ih, List.reverse_cons, List.append_assoc]

theorem foldl_map_cons {α β : Type} (g : α → β) (l : List α) (f : List β) :
    l.foldl (fun b a => g a :: b) f = l.reverse.map g ++ f := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp [ih, List.reverse_cons, List.append_assoc]

/-! ### Replay the restore tape onto env and the frame tape -/

def emitDupEnvProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := EmitScratchLabel
  Var := OpenFoldVar
  main := .emit
  initial := openFoldInit
  code
    | .emit =>
        .peek .restore (fun _ tok =>
          ⟨match tok with | some value => .payload value | none => .none,
            tok.isSome⟩)
          (.branch (fun var => var.present)
            (.pop .restore (fun var _ => var)
              (.push .env OpenFoldVar.payload
                (.push .frames (fun var => payloadFrameTok var.payload)
                  (.load (fun _ => openFoldInit) (.goto fun _ => .emit)))))
            (.load (fun _ => openFoldInit) .halt))

private def edCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (label : Option EmitScratchLabel) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) : (compile (emitDupEnvProg P)).Cfg where
  l := label
  var := openFoldInit
  stk := openFoldStacks P input output env values restore copy depth frames

private def edSystem {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (values copy : List VTok)
    (depth : List Unit) :
    ConsumeSystem (compile (emitDupEnvProg P)).Cfg VTok
      (List VTok × List (FrameTok P)) where
  step := (compile (emitDupEnvProg P)).step
  cfgAt l acc :=
    edCfg P (some .emit) input output acc.1 values l copy depth acc.2
  push a acc := (a :: acc.1, payloadFrameTok a :: acc.2)
  doneCfg acc := edCfg P none input output acc.1 values [] copy depth acc.2
  cons a l acc := by
    simp [emitDupEnvProg, edCfg, openFoldStacks, openFoldInit, compile, vmLayout,
      VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux, OpenFoldVar.payload]
    congr 3
    funext key
    cases key <;> rfl
  nil acc := by
    simp [emitDupEnvProg, edCfg, openFoldStacks, openFoldInit, compile, vmLayout,
      VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux, OpenFoldVar.payload]
    rfl

/-- Replaying the restore tape onto `env` and, wrapped, onto the frame tape. -/
theorem emitDupEnv_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (toks : List VTok) (input output : List Bool)
    (env values copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    machineRun (emitDupEnvProg P)
      (openFoldStacks P input output env values toks copy depth frames)
      (toks.length + 1) =
    some (haltCfg (emitDupEnvProg P)
      (openFoldStacks P input output (toks.reverse ++ env) values [] copy depth
        (toks.reverse.map payloadFrameTok ++ frames))) := by
  have h := (edSystem P input output values copy depth).run_all toks (env, frames)
  simp only [edSystem, foldl_dup] at h
  exact h

/-! ### Replay the restore tape onto the frame tape only -/

def emitToFramesProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := EmitScratchLabel
  Var := OpenFoldVar
  main := .emit
  initial := openFoldInit
  code
    | .emit =>
        .peek .restore (fun _ tok =>
          ⟨match tok with | some value => .payload value | none => .none,
            tok.isSome⟩)
          (.branch (fun var => var.present)
            (.pop .restore (fun var _ => var)
              (.push .frames (fun var => payloadFrameTok var.payload)
                (.load (fun _ => openFoldInit) (.goto fun _ => .emit))))
            (.load (fun _ => openFoldInit) .halt))

private def efCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (label : Option EmitScratchLabel) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) : (compile (emitToFramesProg P)).Cfg where
  l := label
  var := openFoldInit
  stk := openFoldStacks P input output env values restore copy depth frames

private def efSystem {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values copy : List VTok)
    (depth : List Unit) :
    ConsumeSystem (compile (emitToFramesProg P)).Cfg VTok (List (FrameTok P)) where
  step := (compile (emitToFramesProg P)).step
  cfgAt l acc := efCfg P (some .emit) input output env values l copy depth acc
  push a acc := payloadFrameTok a :: acc
  doneCfg acc := efCfg P none input output env values [] copy depth acc
  cons a l acc := by
    simp [emitToFramesProg, efCfg, openFoldStacks, openFoldInit, compile,
      vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux,
      OpenFoldVar.payload]
    congr 3
    funext key
    cases key <;> rfl
  nil acc := by
    simp [emitToFramesProg, efCfg, openFoldStacks, openFoldInit, compile,
      vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux,
      OpenFoldVar.payload]
    rfl

theorem emitToFrames_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (toks : List VTok) (input output : List Bool)
    (env values copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    machineRun (emitToFramesProg P)
      (openFoldStacks P input output env values toks copy depth frames)
      (toks.length + 1) =
    some (haltCfg (emitToFramesProg P)
      (openFoldStacks P input output env values [] copy depth
        (toks.reverse.map payloadFrameTok ++ frames))) := by
  have h := (efSystem P input output env values copy depth).run_all toks frames
  simp only [efSystem, foldl_map_cons] at h
  exact h

end RegisterAutomata.PSpace.Lang.Runtime
