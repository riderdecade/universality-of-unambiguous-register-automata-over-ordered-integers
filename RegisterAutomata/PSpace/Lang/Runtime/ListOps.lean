import RegisterAutomata.PSpace.Lang.Runtime.TokenOps
import RegisterAutomata.PSpace.Lang.Runtime.FoldInitMicros
import RegisterAutomata.PSpace.Lang.Runtime.OpenFoldFrameCorrect
import RegisterAutomata.PSpace.Lang.Runtime.SwapTopValuesCorrect

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

/-! ### Clearing the copy tape -/

def clearCopyProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := EmitScratchLabel
  Var := OpenFoldVar
  main := .emit
  initial := openFoldInit
  code
    | .emit =>
        .peek .copy (fun _ tok =>
          ⟨match tok with | some value => .payload value | none => .none,
            tok.isSome⟩)
          (.branch (fun var => var.present)
            (.pop .copy (fun var _ => var)
              (.load (fun _ => openFoldInit) (.goto fun _ => .emit)))
            (.load (fun _ => openFoldInit) .halt))

private def ccCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (label : Option EmitScratchLabel) (input output : List Bool)
    (env values restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) : (compile (clearCopyProg P)).Cfg where
  l := label
  var := openFoldInit
  stk := openFoldStacks P input output env values restore copy depth frames

private def ccSystem {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values restore : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) :
    ConsumeSystem (compile (clearCopyProg P)).Cfg VTok Unit where
  step := (compile (clearCopyProg P)).step
  cfgAt l _ := ccCfg P (some .emit) input output env values restore l depth frames
  push _ _ := ()
  doneCfg _ := ccCfg P none input output env values restore [] depth frames
  cons a l acc := by
    simp [clearCopyProg, ccCfg, openFoldStacks, openFoldInit, compile, vmLayout,
      VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux, OpenFoldVar.payload]
    congr 3
    funext key
    cases key <;> rfl
  nil acc := by
    simp [clearCopyProg, ccCfg, openFoldStacks, openFoldInit, compile, vmLayout,
      VMKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux, OpenFoldVar.payload]
    rfl

/-- Clearing a copy tape of `n` tokens takes `n + 1` steps. -/
theorem clearCopy_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (toks : List VTok) (input output : List Bool)
    (env values restore : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    machineRun (clearCopyProg P)
      (openFoldStacks P input output env values restore toks depth frames)
      (toks.length + 1) =
    some (haltCfg (clearCopyProg P)
      (openFoldStacks P input output env values restore [] depth frames)) :=
  (ccSystem P input output env values restore depth frames).run_all toks ()

/-! ### `tail` -/

/-- `tail` of a non-empty list: drop the opening bracket, discard the first
element through the copy tape, and put the bracket back. -/
def applyTailBodyProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  (dropValuesTokProg P).seq
    ((moveValueToScratchProg P .copy).seq
      ((clearCopyProg P).seq (pushValuesTokProg P .listOpen)))

def applyTailBodyTime (a : V) : Nat :=
  1 + ((encodeV a).length + (((encodeV a).reverse.length + 1) + 1))

theorem applyTailBody_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (a : V) (xs rest env : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (applyTailBodyProg P)
      (vmBoundaryStacks P input output env (.list (a :: xs) :: rest) frames)
      (applyTailBodyTime a) =
    some (haltCfg (applyTailBodyProg P)
      (vmBoundaryStacks P input output env (.list xs :: rest) frames)) := by
  have e0 : encodeV (.list (a :: xs)) ++ encodeValues rest =
      .listOpen :: (encodeV a ++ (encodeValues xs ++ .close :: encodeValues rest)) := by
    simp [encodeV, encodeValues, List.append_assoc]
  have e1 : encodeV (.list xs) ++ encodeValues rest =
      .listOpen :: (encodeValues xs ++ .close :: encodeValues rest) := by
    simp [encodeV, encodeValues, List.append_assoc]
  have h1 := dropValuesTok_run P .listOpen input output (encodeValues env)
    (encodeV a ++ (encodeValues xs ++ .close :: encodeValues rest)) [] []
    [] (encodeFrames P frames)
  have h2 := moveValueToScratch_run P .copy a
    (encodeValues xs ++ .close :: encodeValues rest) input output
    (encodeValues env) [] [] (encodeFrames P frames)
  simp only [scratchRestoreOf, scratchCopyOf, List.append_nil] at h2
  have h3 := clearCopy_run P (encodeV a).reverse input output (encodeValues env)
    (encodeValues xs ++ .close :: encodeValues rest) [] [] (encodeFrames P frames)
  have h4 := pushValuesTok_run P .listOpen input output (encodeValues env)
    (encodeValues xs ++ .close :: encodeValues rest) [] [] []
    (encodeFrames P frames)
  have hchain := machineRun_seq _ _ _ _ _ h1 (machineRun_seq _ _ _ _ _ h2
    (machineRun_seq _ _ _ _ _ h3 h4))
  rw [vmBoundary_eq_openFold, vmBoundary_eq_openFold]
  have g0 : encodeValues (.list (a :: xs) :: rest) =
      .listOpen :: (encodeV a ++ (encodeValues xs ++ .close :: encodeValues rest)) := e0
  have g1 : encodeValues (.list xs :: rest) =
      .listOpen :: (encodeValues xs ++ .close :: encodeValues rest) := e1
  rw [g0, g1]
  exact hchain

/-! ### `cons` -/

/-- `cons a xs`: swap so that `a` is on top, move it to the restore tape, move
the list's opening bracket to the copy tape, replay `a`, and put the bracket
back. -/
def applyConsProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  (swapTopTwoValuesProg P).seq
    ((moveValueToScratchProg P .restore).seq
      ((valuesToCopyTokProg P).seq
        ((emitScratchProg P .restore).seq (copyToValuesTokProg P))))

def applyConsTime (xs : List V) (a : V) : Nat :=
  swapTopTwoValuesTime (.list xs) a +
    ((encodeV a).length + (1 + (((encodeV a).reverse.length + 1) + 1)))

theorem applyCons_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (a : V) (xs rest env : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (applyConsProg P)
      (vmBoundaryStacks P input output env (.list xs :: a :: rest) frames)
      (applyConsTime xs a) =
    some (haltCfg (applyConsProg P)
      (vmBoundaryStacks P input output env (.list (a :: xs) :: rest) frames)) := by
  have e1 : encodeValues (.list xs :: rest) =
      .listOpen :: (encodeValues xs ++ .close :: encodeValues rest) := by
    simp [encodeV, encodeValues, List.append_assoc]
  have e0 : encodeValues (.list (a :: xs) :: rest) =
      .listOpen :: (encodeV a ++ (encodeValues xs ++ .close :: encodeValues rest)) := by
    simp [encodeV, encodeValues, List.append_assoc]
  have h1 := swapTopTwoValues_run P (.list xs) a rest env input output frames
  have h2 := moveValueToScratch_run P .restore a
    (encodeValues (.list xs :: rest)) input output (encodeValues env) [] []
    (encodeFrames P frames)
  simp only [scratchRestoreOf, scratchCopyOf, List.append_nil] at h2
  have h3 : machineRun (valuesToCopyTokProg P)
      (openFoldStacks P input output (encodeValues env)
        (encodeValues (.list xs :: rest)) (encodeV a).reverse [] []
        (encodeFrames P frames)) 1 =
      some (haltCfg (valuesToCopyTokProg P)
        (openFoldStacks P input output (encodeValues env)
          (encodeValues xs ++ .close :: encodeValues rest) (encodeV a).reverse
          [.listOpen] [] (encodeFrames P frames))) := by
    rw [e1]
    exact valuesToCopyTok_run P .listOpen input output (encodeValues env)
      (encodeValues xs ++ .close :: encodeValues rest) (encodeV a).reverse [] []
      (encodeFrames P frames)
  have h4 := emitScratchRestore_run P (encodeV a).reverse input output
    (encodeValues env) (encodeValues xs ++ .close :: encodeValues rest) [.listOpen]
    [] (encodeFrames P frames)
  rw [List.reverse_reverse] at h4
  have h5 := copyToValuesTok_run P .listOpen input output (encodeValues env)
    (encodeV a ++ (encodeValues xs ++ .close :: encodeValues rest)) [] []
    [] (encodeFrames P frames)
  have h1' := h1
  rw [vmBoundary_eq_openFold, vmBoundary_eq_openFold] at h1'
  have hchain := machineRun_seq _ _ _ _ _ h1' (machineRun_seq _ _ _ _ _ h2
    (machineRun_seq _ _ _ _ _ h3 (machineRun_seq _ _ _ _ _ h4 h5)))
  rw [vmBoundary_eq_openFold, vmBoundary_eq_openFold, e0]
  exact hchain

end RegisterAutomata.PSpace.Lang.Runtime
