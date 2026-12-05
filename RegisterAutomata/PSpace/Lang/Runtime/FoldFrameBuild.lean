import RegisterAutomata.PSpace.Lang.Runtime.OpenFoldFrameEmit

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

/-- Push the given tokens onto the frame tape, first token first. -/
def pushFramesStmt {F : Type} [Fintype F] [DecidableEq F] {P : Program F}
    (toks : List (FrameTok P)) : TM2.Stmt (vmLayout P).Γ Unit Unit :=
  toks.foldr (fun t rest => .push .frames (fun _ => t) rest) .halt

def pushFramesProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (toks : List (FrameTok P)) : Prog (vmLayout P) where
  Label := Unit
  Var := Unit
  main := ()
  initial := ()
  code _ := pushFramesStmt toks

/-- The frame tape of a stack family, with its token type made explicit. -/
def framesOf {F : Type} [Fintype F] [DecidableEq F] {P : Program F}
    (stk : Stacks (vmLayout P)) : List (FrameTok P) := stk VMKey.frames

/-- Replace the frame tape of a stack family. -/
def setFrames {F : Type} [Fintype F] [DecidableEq F] {P : Program F}
    (stk : Stacks (vmLayout P)) (l : List (FrameTok P)) : Stacks (vmLayout P) :=
  Function.update stk VMKey.frames l

private theorem stepAux_pushFramesStmt {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (toks : List (FrameTok P)) (stk : Stacks (vmLayout P)) :
    TM2.stepAux (pushFramesStmt toks) () stk =
      { l := none, var := (),
        stk := setFrames stk (toks.reverse ++ framesOf stk) } := by
  induction toks generalizing stk with
  | nil =>
      show TM2.stepAux (TM2.Stmt.halt : TM2.Stmt (vmLayout P).Γ Unit Unit) () stk = _
      simp [TM2.stepAux, setFrames, framesOf]
  | cons tok toks ih =>
      have step : TM2.stepAux (pushFramesStmt (tok :: toks)) () stk =
          TM2.stepAux (pushFramesStmt toks) ()
            (setFrames stk (tok :: framesOf stk)) := rfl
      rw [step, ih]
      simp [setFrames, framesOf, Function.update_idem, List.reverse_cons,
        List.append_assoc]

/-- Pushing tokens onto the frame tape takes one machine step and reverses
them onto the tape. -/
theorem pushFrames_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (toks : List (FrameTok P)) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    machineRun (pushFramesProg P toks)
      (openFoldStacks P input output env values restore copy depth frames) 1 =
    some (haltCfg (pushFramesProg P toks)
      (openFoldStacks P input output env values restore copy depth
        (toks.reverse ++ frames))) := by
  rw [machineRun_succ, machineRun_zero]
  simp only [Option.bind_some, compile_step, startCfg, TM2.step, pushFramesProg]
  rw [stepAux_pushFramesStmt]
  have e : setFrames
      (openFoldStacks P input output env values restore copy depth frames)
      (toks.reverse ++
        framesOf (openFoldStacks P input output env values restore copy depth
          frames)) =
      openFoldStacks P input output env values restore copy depth
        (toks.reverse ++ frames) := by
    funext key
    cases key <;> simp [setFrames, framesOf, openFoldStacks, Function.update]
  rw [e]
  rfl

/-- Replay the restore tape onto `values` and, token by token, onto the frame
tape: a non-destructive copy of the scratch contents. -/
def emitDupProg {F : Type} [Fintype F] [DecidableEq F]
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
              (.push .values OpenFoldVar.payload
                (.push .frames (fun var => payloadFrameTok var.payload)
                  (.load (fun _ => openFoldInit) (.goto fun _ => .emit)))))
            (.load (fun _ => openFoldInit) .halt))

private abbrev DupCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) := (compile (emitDupProg P)).Cfg

private def dupCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (label : Option EmitScratchLabel) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) : DupCfg P where
  l := label
  var := openFoldInit
  stk := openFoldStacks P input output env values restore copy depth frames

private theorem dupStep_cons {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (tok : VTok) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (emitDupProg P)).step
      (dupCfg P (some .emit) input output env values (tok :: restore) copy depth
        frames) =
    some (dupCfg P (some .emit) input output env (tok :: values) restore copy
      depth (payloadFrameTok tok :: frames)) := by
  simp [emitDupProg, dupCfg, openFoldStacks, openFoldInit, compile, vmLayout,
    VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux, OpenFoldVar.payload]
  congr 3
  funext key
  cases key <;> rfl

private theorem dupStep_nil {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env values copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (emitDupProg P)).step
      (dupCfg P (some .emit) input output env values [] copy depth frames) =
    some (dupCfg P none input output env values [] copy depth frames) := by
  simp [emitDupProg, dupCfg, openFoldStacks, openFoldInit, compile, vmLayout,
    VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux, OpenFoldVar.payload]
  rfl

private def dupRun {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (cfg : DupCfg P) (t : Nat) : Option (DupCfg P) :=
  (fun o => o.bind (compile (emitDupProg P)).step)^[t] (some cfg)

private theorem dupRun_one {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {a b : DupCfg P}
    (h : (compile (emitDupProg P)).step a = some b) : dupRun P a 1 = some b := by
  simpa [dupRun] using h

private theorem dupRun_add {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {a b c : DupCfg P} {m n : Nat}
    (left : dupRun P a m = some b) (right : dupRun P b n = some c) :
    dupRun P a (m + n) = some c := by
  rw [dupRun, Nat.add_comm, Function.iterate_add_apply]
  rw [show (fun o => o.bind (compile (emitDupProg P)).step)^[m] (some a) =
      some b by simpa [dupRun] using left]
  simpa [dupRun] using right

private theorem dupLoop {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (toks : List VTok) (input output : List Bool)
    (env values copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    dupRun P (dupCfg P (some .emit) input output env values toks copy depth
      frames) toks.length =
    some (dupCfg P (some .emit) input output env (toks.reverse ++ values) []
      copy depth (toks.reverse.map payloadFrameTok ++ frames)) := by
  induction toks generalizing values frames with
  | nil => simp [dupRun]
  | cons tok toks ih =>
      simp only [List.length_cons]
      rw [show toks.length + 1 = 1 + toks.length by omega]
      apply dupRun_add
      · exact dupRun_one (dupStep_cons P tok input output env values toks copy
          depth frames)
      · simpa [List.reverse_cons, List.append_assoc] using
          ih (tok :: values) (payloadFrameTok tok :: frames)

/-- Replaying a scratch tape of `n` tokens takes `n + 1` steps; it restores the
tokens on `values` and appends them, wrapped, to the frame tape. -/
theorem emitDup_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (toks : List VTok) (input output : List Bool)
    (env values copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    machineRun (emitDupProg P)
      (openFoldStacks P input output env values toks copy depth frames)
      (toks.length + 1) =
    some (haltCfg (emitDupProg P)
      (openFoldStacks P input output env (toks.reverse ++ values) [] copy depth
        (toks.reverse.map payloadFrameTok ++ frames))) :=
  dupRun_add (dupLoop P toks input output env values copy depth frames)
    (dupRun_one (dupStep_nil P input output env (toks.reverse ++ values) copy
      depth (toks.reverse.map payloadFrameTok ++ frames)))

end RegisterAutomata.PSpace.Lang.Runtime
