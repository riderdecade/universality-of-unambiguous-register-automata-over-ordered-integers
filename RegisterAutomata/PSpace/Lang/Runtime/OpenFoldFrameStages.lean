import RegisterAutomata.PSpace.Lang.Runtime.OpenFoldFrame
import RegisterAutomata.PSpace.Machine.StmtSpace

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

def openFoldStacks {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) : Stacks (vmLayout P)
  | .input => input
  | .output => output
  | .env => env
  | .values => values
  | .restore => restore
  | .copy => copy
  | .depth => depth
  | .frames => frames

private def resetCfg {L : Layout} (Q : Prog L) :
    (compile Q).Cfg → (compile (resetHaltProg Q)).Cfg
  | ⟨some label, var, stk⟩ => ⟨some label, var, stk⟩
  | ⟨none, _, stk⟩ => ⟨none, Q.initial, stk⟩

private theorem stepAux_resetHaltStmt {L : Layout} (Q : Prog L)
    (stmt : TM2.Stmt L.Γ Q.Label Q.Var) (var : Q.Var) (stk : Stacks L) :
    TM2.stepAux (resetHaltStmt Q.initial stmt) var stk =
      resetCfg Q (TM2.stepAux stmt var stk) := by
  induction stmt generalizing var stk with
  | push key value next ih =>
      simp only [resetHaltStmt, Turing.TM2.stepAux]
      exact ih var (Function.update stk key (value var :: stk key))
  | peek key update next ih =>
      simp only [resetHaltStmt, Turing.TM2.stepAux]
      exact ih (update var (stk key).head?) stk
  | pop key update next ih =>
      simp only [resetHaltStmt, Turing.TM2.stepAux]
      exact ih (update var (stk key).head?) (Function.update stk key (stk key).tail)
  | load update next ih =>
      simp only [resetHaltStmt, Turing.TM2.stepAux]
      exact ih (update var) stk
  | branch test yes no ihYes ihNo =>
      cases h : test var <;>
        simp [resetHaltStmt, Turing.TM2.stepAux, h, ihYes, ihNo]
  | goto next => rfl
  | halt => rfl

private theorem step_resetHaltProg {L : Layout} (Q : Prog L)
    {cfg out : (compile Q).Cfg}
    (step : (compile Q).step cfg = some out) :
    (compile (resetHaltProg Q)).step (resetCfg Q cfg) =
      some (resetCfg Q out) := by
  rcases cfg with ⟨label, var, stk⟩
  cases label with
  | none => simp [Turing.TM2.step] at step
  | some label =>
      simp only [compile_step, Turing.TM2.step, resetCfg, resetHaltProg]
      have hout := Option.some.inj step
      subst out
      change some (TM2.stepAux (resetHaltStmt Q.initial (Q.code label)) var stk) = _
      rw [stepAux_resetHaltStmt]
      rfl

private theorem cfgRun_resetHaltProg {L : Layout} (Q : Prog L)
    (cfg out : (compile Q).Cfg) (time : Nat)
    (run : cfgRun Q cfg time = some out) :
    cfgRun (resetHaltProg Q) (resetCfg Q cfg) time =
      some (resetCfg Q out) := by
  induction time generalizing out with
  | zero =>
      have h : cfg = out := Option.some.inj run
      subst out
      rfl
  | succ time ih =>
      rw [show time + 1 = time.succ by omega, Nat.succ_eq_add_one,
        cfgRun_succ] at run ⊢
      cases hprefix : cfgRun Q cfg time with
      | none => simp [hprefix] at run
      | some middle =>
          have hstep : (compile Q).step middle = some out := by
            simpa [hprefix] using run
          rw [ih middle hprefix]
          exact step_resetHaltProg Q hstep

theorem natValidate_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (n : Nat) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    machineRun (natValidateProg P)
      (vmBoundaryStacks P input output env (.nat n :: rest) frames)
      (natValueClassifyTime n) =
    some (haltCfg (natValidateProg P)
      (vmBoundaryStacks P input output env (.nat n :: rest) frames)) := by
  have h := natValueClassify_run P n rest env input output frames
  change cfgRun (natValidateProg P)
    (startCfg (natValidateProg P)
      (vmBoundaryStacks P input output env (.nat n :: rest) frames))
    (natValueClassifyTime n) = _
  have lifted := cfgRun_resetHaltProg (natValueClassifyProg P)
    (startCfg (natValueClassifyProg P)
      (vmBoundaryStacks P input output env (.nat n :: rest) frames))
    (natValueClassifySuccessCfg P (natClassOf n)
      (vmBoundaryStacks P input output env (.nat n :: rest) frames))
    (natValueClassifyTime n) h
  change cfgRun (resetHaltProg (natValueClassifyProg P))
    (resetCfg (natValueClassifyProg P)
      (startCfg (natValueClassifyProg P)
        (vmBoundaryStacks P input output env (.nat n :: rest) frames)))
    (natValueClassifyTime n) = _
  exact lifted

private abbrev HeaderCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) := (compile (openFoldHeaderProg P)).Cfg

private def headerCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (label : Option OpenFoldHeaderLabel)
    (input output : List Bool) (env values restore copy : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) : HeaderCfg P where
  l := label
  var := openFoldInit
  stk := openFoldStacks P input output env values restore copy depth frames

private theorem header_step_tag {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (openFoldHeaderProg P)).step
      (headerCfg P (some .tag) input output env values restore copy depth
        (.inl .foldTag :: frames)) =
    some (headerCfg P (some .outer) input output env values restore copy depth
      frames) := by
  simp [openFoldHeaderProg, headerCfg, openFoldStacks, openFoldInit,
    classifyOpenFoldTok, OpenFoldVar.isFoldTag, compile, vmLayout,
    VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem header_step_outer {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (openFoldHeaderProg P)).step
      (headerCfg P (some .outer) input output env values restore copy depth
        (payloadFrameTok .listOpen :: frames)) =
    some (headerCfg P none input output env values restore copy depth frames) := by
  simp [openFoldHeaderProg, headerCfg, openFoldStacks, openFoldInit,
    classifyOpenFoldTok, OpenFoldVar.isListOpen, payloadFrameTok, compile,
    vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

theorem openFoldHeader_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    machineRun (openFoldHeaderProg P)
      (openFoldStacks P input output env values restore copy depth
        (.inl .foldTag :: payloadFrameTok .listOpen :: frames)) 2 =
    some (haltCfg (openFoldHeaderProg P)
      (openFoldStacks P input output env values restore copy depth frames)) := by
  rw [show 2 = 1 + 1 by omega, machineRun, Function.iterate_add_apply]
  change (fun current => current.bind
    (compile (openFoldHeaderProg P)).step)^[1]
      ((fun current => current.bind
        (compile (openFoldHeaderProg P)).step)^[1]
        (some (headerCfg P (some .tag) input output env values restore copy depth
          (.inl .foldTag :: payloadFrameTok .listOpen :: frames)))) = _
  rw [show (fun current => current.bind
      (compile (openFoldHeaderProg P)).step)^[1]
      (some (headerCfg P (some .tag) input output env values restore copy depth
        (.inl .foldTag :: payloadFrameTok .listOpen :: frames))) =
      some (headerCfg P (some .outer) input output env values restore copy depth
        (payloadFrameTok .listOpen :: frames)) by
    simpa using header_step_tag P input output env values restore copy depth
      (payloadFrameTok .listOpen :: frames)]
  exact header_step_outer P input output env values restore copy depth frames

private abbrev FooterCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) := (compile (openFoldFooterProg P)).Cfg

private def footerCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (label : Option OpenFoldFooterLabel)
    (input output : List Bool) (env values restore copy : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) : FooterCfg P where
  l := label
  var := openFoldInit
  stk := openFoldStacks P input output env values restore copy depth frames

private theorem footer_step_close {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (openFoldFooterProg P)).step
      (footerCfg P (some .close) input output env values restore copy depth
        (payloadFrameTok .close :: frames)) =
    some (footerCfg P (some .frameEnd) input output env values restore copy depth
      frames) := by
  simp [openFoldFooterProg, footerCfg, openFoldStacks, openFoldInit,
    classifyOpenFoldTok, OpenFoldVar.isClose, payloadFrameTok, compile,
    vmLayout, VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

private theorem footer_step_end {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    (compile (openFoldFooterProg P)).step
      (footerCfg P (some .frameEnd) input output env values restore copy depth
        (.inl .frameEnd :: frames)) =
    some (footerCfg P none input output env values restore copy depth frames) := by
  simp [openFoldFooterProg, footerCfg, openFoldStacks, openFoldInit,
    classifyOpenFoldTok, OpenFoldVar.isFrameEnd, compile, vmLayout,
    VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext key
  cases key <;> rfl

theorem openFoldFooter_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    machineRun (openFoldFooterProg P)
      (openFoldStacks P input output env values restore copy depth
        (payloadFrameTok .close :: .inl .frameEnd :: frames)) 2 =
    some (haltCfg (openFoldFooterProg P)
      (openFoldStacks P input output env values restore copy depth frames)) := by
  rw [show 2 = 1 + 1 by omega, machineRun, Function.iterate_add_apply]
  change (fun current => current.bind
    (compile (openFoldFooterProg P)).step)^[1]
      ((fun current => current.bind
        (compile (openFoldFooterProg P)).step)^[1]
        (some (footerCfg P (some .close) input output env values restore copy depth
          (payloadFrameTok .close :: .inl .frameEnd :: frames)))) = _
  rw [show (fun current => current.bind
      (compile (openFoldFooterProg P)).step)^[1]
      (some (footerCfg P (some .close) input output env values restore copy depth
        (payloadFrameTok .close :: .inl .frameEnd :: frames))) =
      some (footerCfg P (some .frameEnd) input output env values restore copy depth
        (.inl .frameEnd :: frames)) by
    simpa using footer_step_close P input output env values restore copy depth
      (.inl .frameEnd :: frames)]
  exact footer_step_end P input output env values restore copy depth frames

/-- Wrapping a program in `resetHaltProg` turns any run that reaches a halted
configuration (whatever its local variable) into a run to the canonical halted
configuration with the same stacks. -/
theorem machineRun_resetHalt {L : Layout} (Q : Prog L) (stk stk' : Stacks L)
    (t : Nat) (c : (compile Q).Cfg) (h : machineRun Q stk t = some c)
    (hl : c.l = none) (hs : c.stk = stk') :
    machineRun (resetHaltProg Q) stk t =
      some (haltCfg (resetHaltProg Q) stk') := by
  have hrun := cfgRun_resetHaltProg Q (startCfg Q stk) c t h
  have hstart : resetCfg Q (startCfg Q stk) = startCfg (resetHaltProg Q) stk := rfl
  rw [hstart] at hrun
  have hend : resetCfg Q c = haltCfg (resetHaltProg Q) stk' := by
    rcases c with ⟨label, var, cstk⟩
    simp only at hl hs
    subst hl hs
    rfl
  rw [hend] at hrun
  exact hrun

end RegisterAutomata.PSpace.Lang.Runtime
