import RegisterAutomata.PSpace.Lang.Runtime.VMEncoding
import RegisterAutomata.PSpace.Machine.StmtSpace

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

inductive SaveCallFrameLabel
  | init | scan | restore | emit
  deriving Fintype, DecidableEq

private def wrapValueTok {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (tok : VTok) : FrameTok P := .inr (.inr tok)

/-- A finite transducer, specialized to `P` and a static return PC, which
prepends the canonical encoding of `.call returnPC env` to the frame stack. -/
def saveCallFrameProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) : Prog (vmLayout P) where
  Label := SaveCallFrameLabel
  Var := Option VTok
  main := .init
  initial := none
  code
    | .init =>
        .push .frames (fun _ => .inl .frameEnd)
          (.push .frames (fun _ => wrapValueTok .close)
            (.goto fun _ => .scan))
    | .scan =>
        .peek .env (fun _ tok => tok)
          (.branch Option.isSome
            (.pop .env (fun var _ => var)
              (.push .restore (fun var => var.getD .close)
                (.push .copy (fun var => var.getD .close)
                  (.load (fun _ => none) (.goto fun _ => .scan)))))
            (.load (fun _ => none) (.goto fun _ => .restore)))
    | .restore =>
        .peek .restore (fun _ tok => tok)
          (.branch Option.isSome
            (.pop .restore (fun var _ => var)
              (.push .env (fun var => var.getD .close)
                (.load (fun _ => none) (.goto fun _ => .restore))))
            (.load (fun _ => none) (.goto fun _ => .emit)))
    | .emit =>
        .peek .copy (fun _ tok => tok)
          (.branch Option.isSome
            (.pop .copy (fun var _ => var)
              (.push .frames (fun var => wrapValueTok (var.getD .close))
                (.load (fun _ => none) (.goto fun _ => .emit))))
            (.push .frames (fun _ => wrapValueTok .listOpen)
              (.push .frames (fun _ => .inr (.inl returnPC))
                (.push .frames (fun _ => .inl .callTag) .halt))))

def saveCallFrameTime (env : List V) : Nat :=
  3 * (encodeValues env).length + 4

private def saveCallStacks {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values restore copy : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) : Stacks (vmLayout P)
  | .input => input
  | .output => output
  | .env => env
  | .values => values
  | .restore => restore
  | .copy => copy
  | .depth => depth
  | .frames => frames

private abbrev SaveCallCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) := (compile (saveCallFrameProg P returnPC)).Cfg

private def saveCallCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (label : Option SaveCallFrameLabel)
    (input output : List Bool) (env values restore copy : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) : SaveCallCfg P returnPC where
  l := label
  var := none
  stk := saveCallStacks P input output env values restore copy depth frames

private theorem step_init {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (saveCallFrameProg P returnPC)).step
      (saveCallCfg P returnPC (some .init) input output env values restore copy depth frames) =
    some (saveCallCfg P returnPC (some .scan) input output env values restore copy depth
      (wrapValueTok .close :: .inl .frameEnd :: frames)) := by
  simp [saveCallFrameProg, saveCallCfg, saveCallStacks, wrapValueTok, compile,
    vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_scan_cons {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (tok : VTok) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (saveCallFrameProg P returnPC)).step
      (saveCallCfg P returnPC (some .scan) input output (tok :: env) values
        restore copy depth frames) =
    some (saveCallCfg P returnPC (some .scan) input output env values
      (tok :: restore) (tok :: copy) depth frames) := by
  simp [saveCallFrameProg, saveCallCfg, saveCallStacks, compile, vmLayout,
    VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_scan_nil {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (input output : List Bool)
    (values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (saveCallFrameProg P returnPC)).step
      (saveCallCfg P returnPC (some .scan) input output [] values restore copy depth frames) =
    some (saveCallCfg P returnPC (some .restore) input output [] values restore copy depth frames) := by
  simp [saveCallFrameProg, saveCallCfg, saveCallStacks, compile, vmLayout,
    VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  rfl

private theorem step_restore_cons {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (tok : VTok) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (saveCallFrameProg P returnPC)).step
      (saveCallCfg P returnPC (some .restore) input output env values
        (tok :: restore) copy depth frames) =
    some (saveCallCfg P returnPC (some .restore) input output (tok :: env) values
      restore copy depth frames) := by
  simp [saveCallFrameProg, saveCallCfg, saveCallStacks, compile, vmLayout,
    VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_restore_nil {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (input output : List Bool)
    (env values copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (saveCallFrameProg P returnPC)).step
      (saveCallCfg P returnPC (some .restore) input output env values [] copy depth frames) =
    some (saveCallCfg P returnPC (some .emit) input output env values [] copy depth frames) := by
  simp [saveCallFrameProg, saveCallCfg, saveCallStacks, compile, vmLayout,
    VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  rfl

private theorem step_emit_cons {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (tok : VTok) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (saveCallFrameProg P returnPC)).step
      (saveCallCfg P returnPC (some .emit) input output env values restore
        (tok :: copy) depth frames) =
    some (saveCallCfg P returnPC (some .emit) input output env values restore copy depth
      (wrapValueTok tok :: frames)) := by
  simp [saveCallFrameProg, saveCallCfg, saveCallStacks, wrapValueTok, compile,
    vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_emit_nil {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (input output : List Bool)
    (env values restore : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (saveCallFrameProg P returnPC)).step
      (saveCallCfg P returnPC (some .emit) input output env values restore [] depth frames) =
    some (saveCallCfg P returnPC none input output env values restore [] depth
      (.inl .callTag :: .inr (.inl returnPC) :: wrapValueTok .listOpen :: frames)) := by
  simp [saveCallFrameProg, saveCallCfg, saveCallStacks, wrapValueTok, compile,
    vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private def saveCallRunFrom {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (cfg : SaveCallCfg P returnPC) (time : Nat) :
    Option (SaveCallCfg P returnPC) :=
  (fun current => current.bind (compile (saveCallFrameProg P returnPC)).step)^[time]
    (some cfg)

private theorem runFrom_one {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {returnPC : PC P} {a b : SaveCallCfg P returnPC}
    (step : (compile (saveCallFrameProg P returnPC)).step a = some b) :
    saveCallRunFrom P returnPC a 1 = some b := by
  simpa [saveCallRunFrom] using step

private theorem runFrom_add {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {returnPC : PC P} {a b c : SaveCallCfg P returnPC} {m n : Nat}
    (left : saveCallRunFrom P returnPC a m = some b)
    (right : saveCallRunFrom P returnPC b n = some c) :
    saveCallRunFrom P returnPC a (m + n) = some c := by
  rw [saveCallRunFrom, Nat.add_comm, Function.iterate_add_apply]
  rw [show (fun current => current.bind
      (compile (saveCallFrameProg P returnPC)).step)^[m] (some a) = some b by
    simpa [saveCallRunFrom] using left]
  simpa [saveCallRunFrom] using right

private theorem scan_all {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (source : List VTok)
    (input output : List Bool) (values restore copy : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) :
    saveCallRunFrom P returnPC
      (saveCallCfg P returnPC (some .scan) input output source values restore copy depth frames)
      source.length =
    some (saveCallCfg P returnPC (some .scan) input output [] values
      (source.reverse ++ restore) (source.reverse ++ copy) depth frames) := by
  induction source generalizing restore copy with
  | nil => simp [saveCallRunFrom, saveCallCfg]
  | cons tok source ih =>
      rw [List.length_cons, show source.length + 1 = 1 + source.length by omega]
      apply runFrom_add
      · exact runFrom_one (step_scan_cons P returnPC tok input output source values
          restore copy depth frames)
      · simpa [List.reverse_cons, List.append_assoc] using ih (tok :: restore) (tok :: copy)

private theorem restore_all {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (source : List VTok)
    (input output : List Bool) (env values copy : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) :
    saveCallRunFrom P returnPC
      (saveCallCfg P returnPC (some .restore) input output env values source copy depth frames)
      source.length =
    some (saveCallCfg P returnPC (some .restore) input output
      (source.reverse ++ env) values [] copy depth frames) := by
  induction source generalizing env with
  | nil => simp [saveCallRunFrom, saveCallCfg]
  | cons tok source ih =>
      rw [List.length_cons, show source.length + 1 = 1 + source.length by omega]
      apply runFrom_add
      · exact runFrom_one (step_restore_cons P returnPC tok input output env values
          source copy depth frames)
      · simpa [List.reverse_cons, List.append_assoc] using ih (tok :: env)

private theorem emit_all {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (source : List VTok)
    (input output : List Bool) (env values restore : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) :
    saveCallRunFrom P returnPC
      (saveCallCfg P returnPC (some .emit) input output env values restore source depth frames)
      source.length =
    some (saveCallCfg P returnPC (some .emit) input output env values restore [] depth
      (source.reverse.map wrapValueTok ++ frames)) := by
  induction source generalizing frames with
  | nil => simp [saveCallRunFrom, saveCallCfg]
  | cons tok source ih =>
      rw [List.length_cons, show source.length + 1 = 1 + source.length by omega]
      apply runFrom_add
      · exact runFrom_one (step_emit_cons P returnPC tok input output env values
          restore source depth frames)
      · simpa [List.reverse_cons, List.map_append, List.append_assoc] using
          ih (wrapValueTok tok :: frames)

private theorem boundary_as_saveCallStacks {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List V)
    (frames : List (Frame P)) :
    vmBoundaryStacks P input output env values frames =
      saveCallStacks P input output (encodeValues env) (encodeValues values)
        [] [] [] (encodeFrames P frames) := by
  funext key
  cases key <;> rfl

private theorem call_frame_tokens {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (env : List V) :
    encodeFrame P (.call returnPC env) =
      .inl .callTag :: .inr (.inl returnPC) :: wrapValueTok .listOpen ::
        (encodeValues env).map wrapValueTok ++
          [wrapValueTok .close, .inl .frameEnd] := by
  simp only [encodeFrame]
  change .inl .callTag :: .inr (.inl returnPC) ::
      ((encodeV (.list env)).map
        (fun tok => (Sum.inr (Sum.inr tok) : FrameTok P)) ++ [.inl .frameEnd]) = _
  simp [encodeV, encodeValues, wrapValueTok, List.map_append, List.append_assoc]

theorem saveCallFrame_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (input output : List Bool)
    (env values : List V) (frames : List (Frame P)) :
    machineRun (saveCallFrameProg P returnPC)
      (vmBoundaryStacks P input output env values frames)
      (saveCallFrameTime env) =
    some (haltCfg (saveCallFrameProg P returnPC)
      (vmBoundaryStacks P input output env values (.call returnPC env :: frames))) := by
  rw [boundary_as_saveCallStacks, boundary_as_saveCallStacks]
  change saveCallRunFrom P returnPC
    (saveCallCfg P returnPC (some .init) input output (encodeValues env)
      (encodeValues values) [] [] [] (encodeFrames P frames))
    (saveCallFrameTime env) = _
  have hi := runFrom_one (step_init P returnPC input output (encodeValues env)
    (encodeValues values) [] [] [] (encodeFrames P frames))
  have hs := scan_all P returnPC (encodeValues env) input output
    (encodeValues values) [] [] []
    (wrapValueTok .close :: .inl .frameEnd :: encodeFrames P frames)
  have hs' : saveCallRunFrom P returnPC
      (saveCallCfg P returnPC (some .scan) input output (encodeValues env)
        (encodeValues values) [] [] []
        (wrapValueTok .close :: .inl .frameEnd :: encodeFrames P frames))
      (encodeValues env).length =
    some (saveCallCfg P returnPC (some .scan) input output []
      (encodeValues values) (encodeValues env).reverse (encodeValues env).reverse []
      (wrapValueTok .close :: .inl .frameEnd :: encodeFrames P frames)) := by
    simpa using hs
  have hsn := runFrom_one (step_scan_nil P returnPC input output
    (encodeValues values) (encodeValues env).reverse (encodeValues env).reverse []
    (wrapValueTok .close :: .inl .frameEnd :: encodeFrames P frames))
  have hr := restore_all P returnPC (encodeValues env).reverse input output []
    (encodeValues values) (encodeValues env).reverse []
    (wrapValueTok .close :: .inl .frameEnd :: encodeFrames P frames)
  have hr' : saveCallRunFrom P returnPC
      (saveCallCfg P returnPC (some .restore) input output []
        (encodeValues values) (encodeValues env).reverse (encodeValues env).reverse []
        (wrapValueTok .close :: .inl .frameEnd :: encodeFrames P frames))
      (encodeValues env).length =
    some (saveCallCfg P returnPC (some .restore) input output (encodeValues env)
      (encodeValues values) [] (encodeValues env).reverse []
      (wrapValueTok .close :: .inl .frameEnd :: encodeFrames P frames)) := by
    simpa using hr
  have hrn := runFrom_one (step_restore_nil P returnPC input output
    (encodeValues env) (encodeValues values) (encodeValues env).reverse []
    (wrapValueTok .close :: .inl .frameEnd :: encodeFrames P frames))
  have he := emit_all P returnPC (encodeValues env).reverse input output
    (encodeValues env) (encodeValues values) [] []
    (wrapValueTok .close :: .inl .frameEnd :: encodeFrames P frames)
  have he' : saveCallRunFrom P returnPC
      (saveCallCfg P returnPC (some .emit) input output (encodeValues env)
        (encodeValues values) [] (encodeValues env).reverse []
        (wrapValueTok .close :: .inl .frameEnd :: encodeFrames P frames))
      (encodeValues env).length =
    some (saveCallCfg P returnPC (some .emit) input output (encodeValues env)
      (encodeValues values) [] [] []
      ((encodeValues env).map wrapValueTok ++
        wrapValueTok .close :: .inl .frameEnd :: encodeFrames P frames)) := by
    simpa using he
  have hef := runFrom_one (step_emit_nil P returnPC input output
    (encodeValues env) (encodeValues values) [] []
    ((encodeValues env).map wrapValueTok ++
      wrapValueTok .close :: .inl .frameEnd :: encodeFrames P frames))
  have run := runFrom_add hi (runFrom_add hs' (runFrom_add hsn
    (runFrom_add hr' (runFrom_add hrn (runFrom_add he' hef)))))
  change saveCallRunFrom P returnPC _ _ =
    some (saveCallCfg P returnPC none input output (encodeValues env)
      (encodeValues values) [] [] [] (encodeFrames P (.call returnPC env :: frames)))
  simp only [encodeFrames, List.flatMap_cons]
  rw [call_frame_tokens]
  have htime : saveCallFrameTime env =
      1 + ((encodeValues env).length +
        (1 + ((encodeValues env).length +
          (1 + ((encodeValues env).length + 1))))) := by
    unfold saveCallFrameTime
    omega
  rw [htime]
  simpa [encodeFrames] using run

theorem saveCallFrame_after_halt {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (input output : List Bool)
    (env values : List V) (frames : List (Frame P)) :
    machineRun (saveCallFrameProg P returnPC)
      (vmBoundaryStacks P input output env values frames)
      (saveCallFrameTime env + 1) = none := by
  rw [machineRun_succ, saveCallFrame_run]
  rfl

private theorem saveCallFrame_maxPushes {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (label : SaveCallFrameLabel) :
    ((saveCallFrameProg P returnPC).code label).maxPushes ≤ 3 := by
  cases label <;> simp [saveCallFrameProg, Turing.TM2.Stmt.maxPushes]

private theorem saveCallFrame_total_at {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (input output : List Bool)
    (env values : List V) (frames : List (Frame P))
    (time : Nat) (cfg : SaveCallCfg P returnPC)
    (run : machineRun (saveCallFrameProg P returnPC)
      (vmBoundaryStacks P input output env values frames) time = some cfg) :
    total (vmLayout P) cfg.stk ≤
      total (vmLayout P) (vmBoundaryStacks P input output env values frames) +
        3 * time := by
  induction time generalizing cfg with
  | zero =>
      rw [machineRun_zero] at run
      have hcfg := Option.some.inj run
      subst cfg
      simp [startCfg]
  | succ time ih =>
      rw [machineRun_succ] at run
      cases previous : machineRun (saveCallFrameProg P returnPC)
          (vmBoundaryStacks P input output env values frames) time with
      | none => simp [previous] at run
      | some before =>
          have step : (compile (saveCallFrameProg P returnPC)).step before = some cfg := by
            simpa [previous] using run
          rcases before with ⟨label, var, stk⟩
          cases label with
          | none => simp [Turing.TM2.step] at step
          | some label =>
              have hgrowth := prog_step_total_le (saveCallFrameProg P returnPC)
                label var stk cfg step
              have hpush := saveCallFrame_maxPushes P returnPC label
              have hbefore := ih ⟨some label, var, stk⟩ previous
              have hbefore' : total (vmLayout P) stk ≤
                  total (vmLayout P)
                    (vmBoundaryStacks P input output env values frames) + 3 * time := by
                simpa using hbefore
              omega

theorem saveCallFrame_exec {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (returnPC : PC P) (input output : List Bool)
    (env values : List V) (frames : List (Frame P)) :
    Exec (saveCallFrameProg P returnPC)
      (vmBoundaryStacks P input output env values frames)
      (vmBoundaryStacks P input output env values (.call returnPC env :: frames))
      (saveCallFrameTime env)
      (total (vmLayout P) (vmBoundaryStacks P input output env values frames) +
        3 * saveCallFrameTime env) := by
  constructor
  · exact saveCallFrame_run P returnPC input output env values frames
  · intro time cfg run
    have htime : time ≤ saveCallFrameTime env := by
      by_contra hle
      have hlate : saveCallFrameTime env + 1 ≤ time := by omega
      have hnone := machineRun_none_of_le (saveCallFrameProg P returnPC)
        (vmBoundaryStacks P input output env values frames)
        (saveCallFrame_after_halt P returnPC input output env values frames) hlate
      rw [run] at hnone
      contradiction
    exact (saveCallFrame_total_at P returnPC input output env values frames
      time cfg run).trans (by omega)

end RegisterAutomata.PSpace.Lang.Runtime
