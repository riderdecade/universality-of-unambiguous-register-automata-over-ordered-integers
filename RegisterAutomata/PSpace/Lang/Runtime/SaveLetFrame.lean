import RegisterAutomata.PSpace.Lang.Runtime.VMEncoding
import RegisterAutomata.PSpace.Machine.StmtSpace

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

inductive SaveLetFrameLabel
  | init | scan | restore | emit
  deriving Fintype, DecidableEq

private def wrapFrameTok {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (tok : VTok) : FrameTok P := .inr (.inr tok)

/-- A fixed-program finite transducer which saves the current environment as a
`letE` frame.  It does not perform the separate `enterLet` value move. -/
def saveLetFrameProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := SaveLetFrameLabel
  Var := Option VTok
  main := .init
  initial := none
  code
    | .init =>
        TM2.Stmt.push .frames (fun _ => .inl .frameEnd)
          (TM2.Stmt.push .frames (fun _ => wrapFrameTok .close)
            (TM2.Stmt.goto fun _ => .scan))
    | .scan =>
        TM2.Stmt.peek .env (fun _ tok => tok)
          (TM2.Stmt.branch Option.isSome
            (TM2.Stmt.pop .env (fun var _ => var)
              (TM2.Stmt.push .restore (fun var => var.getD .close)
                (TM2.Stmt.push .copy (fun var => var.getD .close)
                  (TM2.Stmt.load (fun _ => none)
                    (TM2.Stmt.goto fun _ => .scan)))))
            (TM2.Stmt.load (fun _ => none)
              (TM2.Stmt.goto fun _ => .restore)))
    | .restore =>
        TM2.Stmt.peek .restore (fun _ tok => tok)
          (TM2.Stmt.branch Option.isSome
            (TM2.Stmt.pop .restore (fun var _ => var)
              (TM2.Stmt.push .env (fun var => var.getD .close)
                (TM2.Stmt.load (fun _ => none)
                  (TM2.Stmt.goto fun _ => .restore))))
            (TM2.Stmt.load (fun _ => none)
              (TM2.Stmt.goto fun _ => .emit)))
    | .emit =>
        TM2.Stmt.peek .copy (fun _ tok => tok)
          (TM2.Stmt.branch Option.isSome
            (TM2.Stmt.pop .copy (fun var _ => var)
              (TM2.Stmt.push .frames (fun var => wrapFrameTok (var.getD .close))
                (TM2.Stmt.load (fun _ => none)
                  (TM2.Stmt.goto fun _ => .emit))))
            (TM2.Stmt.push .frames (fun _ => wrapFrameTok .listOpen)
              (TM2.Stmt.push .frames (fun _ => .inl .letTag)
                TM2.Stmt.halt)))

private def saveLetFrameStacks {F : Type} [Fintype F] [DecidableEq F]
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

private abbrev SaveLetFrameCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) := (compile (saveLetFrameProg P)).Cfg

private def saveLetFrameCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (label : Option SaveLetFrameLabel)
    (input output : List Bool) (env values restore copy : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) : SaveLetFrameCfg P where
  l := label
  var := none
  stk := saveLetFrameStacks P input output env values restore copy depth frames

private theorem step_init {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values restore copy : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) :
    (compile (saveLetFrameProg P)).step
      (saveLetFrameCfg P (some .init) input output env values restore copy depth frames) =
    some (saveLetFrameCfg P (some .scan) input output env values restore copy depth
      (wrapFrameTok .close :: .inl .frameEnd :: frames)) := by
  simp [saveLetFrameProg, saveLetFrameCfg, saveLetFrameStacks, wrapFrameTok,
    compile, vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_scan_cons {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (tok : VTok) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (saveLetFrameProg P)).step
      (saveLetFrameCfg P (some .scan) input output (tok :: env) values restore copy
        depth frames) =
    some (saveLetFrameCfg P (some .scan) input output env values (tok :: restore)
      (tok :: copy) depth frames) := by
  simp [saveLetFrameProg, saveLetFrameCfg, saveLetFrameStacks, compile, vmLayout,
    VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_scan_nil {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (values restore copy : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) :
    (compile (saveLetFrameProg P)).step
      (saveLetFrameCfg P (some .scan) input output [] values restore copy depth frames) =
    some (saveLetFrameCfg P (some .restore) input output [] values restore copy depth
      frames) := by
  simp [saveLetFrameProg, saveLetFrameCfg, saveLetFrameStacks, compile, vmLayout,
    VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  change @some (SaveLetFrameCfg P) _ = @some (SaveLetFrameCfg P) _
  rfl

private theorem step_restore_cons {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (tok : VTok) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (saveLetFrameProg P)).step
      (saveLetFrameCfg P (some .restore) input output env values (tok :: restore) copy
        depth frames) =
    some (saveLetFrameCfg P (some .restore) input output (tok :: env) values restore
      copy depth frames) := by
  simp [saveLetFrameProg, saveLetFrameCfg, saveLetFrameStacks, compile, vmLayout,
    VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_restore_nil {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values copy : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) :
    (compile (saveLetFrameProg P)).step
      (saveLetFrameCfg P (some .restore) input output env values [] copy depth frames) =
    some (saveLetFrameCfg P (some .emit) input output env values [] copy depth frames) := by
  simp [saveLetFrameProg, saveLetFrameCfg, saveLetFrameStacks, compile, vmLayout,
    VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  change @some (SaveLetFrameCfg P) _ = @some (SaveLetFrameCfg P) _
  rfl

private theorem step_emit_cons {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (tok : VTok) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (saveLetFrameProg P)).step
      (saveLetFrameCfg P (some .emit) input output env values restore (tok :: copy)
        depth frames) =
    some (saveLetFrameCfg P (some .emit) input output env values restore copy depth
      (wrapFrameTok tok :: frames)) := by
  simp [saveLetFrameProg, saveLetFrameCfg, saveLetFrameStacks, wrapFrameTok,
    compile, vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem step_emit_nil {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values restore : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) :
    (compile (saveLetFrameProg P)).step
      (saveLetFrameCfg P (some .emit) input output env values restore [] depth frames) =
    some (saveLetFrameCfg P none input output env values restore [] depth
      (.inl .letTag :: wrapFrameTok .listOpen :: frames)) := by
  simp [saveLetFrameProg, saveLetFrameCfg, saveLetFrameStacks, wrapFrameTok,
    compile, vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private def saveLetRunFrom {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (cfg : SaveLetFrameCfg P) (time : Nat) :
    Option (SaveLetFrameCfg P) :=
  (fun current => current.bind (compile (saveLetFrameProg P)).step)^[time] (some cfg)

private theorem saveLetRunFrom_one {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {a b : SaveLetFrameCfg P}
    (h : (compile (saveLetFrameProg P)).step a = some b) :
    saveLetRunFrom P a 1 = some b := by simpa [saveLetRunFrom] using h

private theorem saveLetRunFrom_add {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {a b c : SaveLetFrameCfg P} {n m : Nat}
    (h₁ : saveLetRunFrom P a n = some b)
    (h₂ : saveLetRunFrom P b m = some c) :
    saveLetRunFrom P a (n + m) = some c := by
  rw [saveLetRunFrom, Nat.add_comm, Function.iterate_add_apply]
  rw [show (fun current => current.bind (compile (saveLetFrameProg P)).step)^[n]
      (some a) = some b by simpa [saveLetRunFrom] using h₁]
  simpa [saveLetRunFrom] using h₂

private theorem scan_all {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (source : List VTok) (input output : List Bool)
    (values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    saveLetRunFrom P
      (saveLetFrameCfg P (some .scan) input output source values restore copy depth frames)
      source.length =
    some (saveLetFrameCfg P (some .scan) input output [] values
      (source.reverse ++ restore) (source.reverse ++ copy) depth frames) := by
  induction source generalizing restore copy with
  | nil => simp [saveLetRunFrom, saveLetFrameCfg]
  | cons tok source ih =>
      rw [List.length_cons, show source.length + 1 = 1 + source.length by omega]
      apply saveLetRunFrom_add
      · exact saveLetRunFrom_one (step_scan_cons P tok input output source values
          restore copy depth frames)
      · simpa [List.reverse_cons, List.append_assoc] using ih (tok :: restore) (tok :: copy)

private theorem restore_all {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (restore : List VTok) (input output : List Bool)
    (env values copy : List VTok) (depth : List Unit) (frames : List (FrameTok P)) :
    saveLetRunFrom P
      (saveLetFrameCfg P (some .restore) input output env values restore copy depth frames)
      restore.length =
    some (saveLetFrameCfg P (some .restore) input output
      (restore.reverse ++ env) values [] copy depth frames) := by
  induction restore generalizing env with
  | nil => simp [saveLetRunFrom, saveLetFrameCfg]
  | cons tok restore ih =>
      rw [List.length_cons, show restore.length + 1 = 1 + restore.length by omega]
      apply saveLetRunFrom_add
      · exact saveLetRunFrom_one (step_restore_cons P tok input output env values
          restore copy depth frames)
      · simpa [List.reverse_cons, List.append_assoc] using ih (tok :: env)

private theorem emit_all {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (copy : List VTok) (input output : List Bool)
    (env values restore : List VTok) (depth : List Unit) (frames : List (FrameTok P)) :
    saveLetRunFrom P
      (saveLetFrameCfg P (some .emit) input output env values restore copy depth frames)
      copy.length =
    some (saveLetFrameCfg P (some .emit) input output env values restore [] depth
      (copy.reverse.map wrapFrameTok ++ frames)) := by
  induction copy generalizing frames with
  | nil => simp [saveLetRunFrom, saveLetFrameCfg]
  | cons tok copy ih =>
      rw [List.length_cons, show copy.length + 1 = 1 + copy.length by omega]
      apply saveLetRunFrom_add
      · exact saveLetRunFrom_one (step_emit_cons P tok input output env values
          restore copy depth frames)
      · simpa [List.reverse_cons, List.map_append, List.append_assoc] using
          ih (wrapFrameTok tok :: frames)

private theorem boundary_as_saveStacks {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List V)
    (frames : List (Frame P)) :
    vmBoundaryStacks P input output env values frames =
      saveLetFrameStacks P input output (encodeValues env) (encodeValues values)
        [] [] [] (encodeFrames P frames) := by
  funext key
  cases key <;> rfl

private theorem let_frame_tokens {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (env : List V) :
    encodeFrame P (.letE env) =
      .inl .letTag :: wrapFrameTok .listOpen ::
        (encodeValues env).map wrapFrameTok ++
          [wrapFrameTok .close, .inl .frameEnd] := by
  simp only [encodeFrame]
  change .inl .letTag ::
      ((encodeV (.list env)).map
        (fun tok => (Sum.inr (Sum.inr tok) : FrameTok P)) ++ [.inl .frameEnd]) =
    .inl .letTag :: wrapFrameTok .listOpen ::
    (encodeValues env).map wrapFrameTok ++ [wrapFrameTok .close, .inl .frameEnd]
  simp [encodeV, encodeValues, wrapFrameTok, List.map_append]

theorem saveLetFrame_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List V)
    (frames : List (Frame P)) :
    machineRun (saveLetFrameProg P)
      (vmBoundaryStacks P input output env values frames)
      (3 * (encodeValues env).length + 4) =
    some (haltCfg (saveLetFrameProg P)
      (vmBoundaryStacks P input output env values (.letE env :: frames))) := by
  rw [boundary_as_saveStacks, boundary_as_saveStacks]
  change saveLetRunFrom P
    (saveLetFrameCfg P (some .init) input output (encodeValues env)
      (encodeValues values) [] [] [] (encodeFrames P frames))
    (3 * (encodeValues env).length + 4) = _
  have hi := saveLetRunFrom_one (step_init P input output (encodeValues env)
    (encodeValues values) [] [] [] (encodeFrames P frames))
  have hs := scan_all P (encodeValues env) input output (encodeValues values) [] [] []
    (wrapFrameTok .close :: .inl .frameEnd :: encodeFrames P frames)
  have hsr := saveLetRunFrom_one (step_scan_nil P input output (encodeValues values)
    (encodeValues env).reverse (encodeValues env).reverse []
    (wrapFrameTok .close :: .inl .frameEnd :: encodeFrames P frames))
  have hr := restore_all P (encodeValues env).reverse input output []
    (encodeValues values) (encodeValues env).reverse []
    (wrapFrameTok .close :: .inl .frameEnd :: encodeFrames P frames)
  have hre := saveLetRunFrom_one (step_restore_nil P input output (encodeValues env)
    (encodeValues values) (encodeValues env).reverse []
    (wrapFrameTok .close :: .inl .frameEnd :: encodeFrames P frames))
  have he := emit_all P (encodeValues env).reverse input output (encodeValues env)
    (encodeValues values) [] []
    (wrapFrameTok .close :: .inl .frameEnd :: encodeFrames P frames)
  have hf := saveLetRunFrom_one (step_emit_nil P input output (encodeValues env)
    (encodeValues values) [] []
    ((encodeValues env).map wrapFrameTok ++
      wrapFrameTok .close :: .inl .frameEnd :: encodeFrames P frames))
  have h₁ := saveLetRunFrom_add hi hs
  have h₂ := saveLetRunFrom_add h₁ (by simpa using hsr)
  have h₃ := saveLetRunFrom_add h₂ hr
  have h₄ := saveLetRunFrom_add h₃ (by simpa using hre)
  have h₅ := saveLetRunFrom_add h₄ he
  have h := saveLetRunFrom_add h₅ (by simpa using hf)
  rw [show 3 * (encodeValues env).length + 4 =
      1 + ((encodeValues env).length +
        (1 + ((encodeValues env).length +
          (1 + ((encodeValues env).length + 1))))) by omega]
  change saveLetRunFrom P _ _ = some (saveLetFrameCfg P none input output
    (encodeValues env) (encodeValues values) [] [] []
      (encodeFrames P (.letE env :: frames)))
  simp only [encodeFrames, List.flatMap_cons]
  rw [let_frame_tokens]
  have htime :
      1 + (encodeValues env).length + 1 + (encodeValues env).length + 1 +
          (encodeValues env).length + 1 =
        1 + ((encodeValues env).length +
          (1 + ((encodeValues env).length +
            (1 + ((encodeValues env).length + 1))))) := by omega
  rw [← htime]
  simpa [encodeFrames, List.append_assoc] using h

theorem saveLetFrame_run_after_halt {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List V)
    (frames : List (Frame P)) :
    machineRun (saveLetFrameProg P)
      (vmBoundaryStacks P input output env values frames)
      (3 * (encodeValues env).length + 5) = none := by
  rw [show 3 * (encodeValues env).length + 5 =
      (3 * (encodeValues env).length + 4) + 1 by omega,
    machineRun_succ, saveLetFrame_run]
  rfl

private theorem saveLetFrame_code_maxPushes
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (label : SaveLetFrameLabel) :
    ((saveLetFrameProg P).code label).maxPushes ≤ 2 := by
  cases label <;> simp [saveLetFrameProg, TM2.Stmt.maxPushes]

private theorem saveLetFrame_step_total_le
    {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {cfg cfg' : SaveLetFrameCfg P}
    (step : (compile (saveLetFrameProg P)).step cfg = some cfg') :
    total (vmLayout P) cfg'.stk ≤ total (vmLayout P) cfg.stk + 2 := by
  rcases cfg with ⟨label, var, stk⟩
  change total (vmLayout P) cfg'.stk ≤ total (vmLayout P) stk + 2
  cases label with
  | none => simp [Turing.TM2.step] at step
  | some label =>
      have hstep := prog_step_total_le (saveLetFrameProg P) label var stk cfg' step
      have hpush := saveLetFrame_code_maxPushes P label
      exact hstep.trans (Nat.add_le_add_left hpush _)

private theorem saveLetFrame_total_at
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List V)
    (frames : List (Frame P)) (time : Nat) (cfg : SaveLetFrameCfg P)
    (run : machineRun (saveLetFrameProg P)
      (vmBoundaryStacks P input output env values frames) time = some cfg) :
    total (vmLayout P) cfg.stk ≤
      total (vmLayout P) (vmBoundaryStacks P input output env values frames) +
        2 * time := by
  induction time generalizing cfg with
  | zero =>
      rw [machineRun_zero] at run
      have hc := Option.some.inj run
      subst cfg
      rfl
  | succ time ih =>
      rw [machineRun_succ] at run
      cases previous : machineRun (saveLetFrameProg P)
          (vmBoundaryStacks P input output env values frames) time with
      | none => simp [previous] at run
      | some before =>
          have step : (compile (saveLetFrameProg P)).step before = some cfg := by
            simpa [previous] using run
          have hstep := saveLetFrame_step_total_le step
          have hprev := ih before previous
          omega

private theorem saveLetFrame_none_later
    {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (initialStacks : Stacks (vmLayout P)) (time : Nat)
    (halted : machineRun (saveLetFrameProg P) initialStacks time = none) (extra : Nat) :
    machineRun (saveLetFrameProg P) initialStacks (time + extra) = none := by
  induction extra with
  | zero => simpa using halted
  | succ extra ih =>
      rw [show time + (extra + 1) = (time + extra) + 1 by omega,
        machineRun_succ, ih]
      rfl

theorem saveLetFrame_exec {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List V)
    (frames : List (Frame P)) :
    Exec (saveLetFrameProg P)
      (vmBoundaryStacks P input output env values frames)
      (vmBoundaryStacks P input output env values (.letE env :: frames))
      (3 * (encodeValues env).length + 4)
      (total (vmLayout P) (vmBoundaryStacks P input output env values frames) +
        2 * (3 * (encodeValues env).length + 4)) := by
  constructor
  · exact saveLetFrame_run P input output env values frames
  · intro time cfg run
    have htotal := saveLetFrame_total_at P input output env values frames time cfg run
    have htime : time ≤ 3 * (encodeValues env).length + 4 := by
      by_contra h
      have hlate : 3 * (encodeValues env).length + 4 < time := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlate
      have halted := saveLetFrame_run_after_halt P input output env values frames
      have later := saveLetFrame_none_later P
        (vmBoundaryStacks P input output env values frames)
        (3 * (encodeValues env).length + 5) halted k
      rw [show 3 * (encodeValues env).length + 4 + k + 1 =
          (3 * (encodeValues env).length + 5) + k by omega, later] at run
      simp at run
    omega

end RegisterAutomata.PSpace.Lang.Runtime
