import RegisterAutomata.PSpace.Lang.Runtime.OpenFoldFrameEmit
import RegisterAutomata.PSpace.Lang.Runtime.OpenFoldFrameMove
import RegisterAutomata.PSpace.Lang.Runtime.OpenFoldFrameRead
import RegisterAutomata.PSpace.Lang.Runtime.OpenFoldFrameSaved
import RegisterAutomata.PSpace.Lang.Runtime.OpenFoldFrameValidate

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

theorem payloadFrameTok_fun {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} :
    (payloadFrameTok : VTok → FrameTok P) = fun tok => Sum.inr (Sum.inr tok) :=
  rfl

theorem foldFrame_tape {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (index remaining : Nat) (saved : List V)
    (frames : List (Frame P)) :
    encodeFrames P (.fold index remaining saved :: frames) =
      .inl .foldTag :: payloadFrameTok .listOpen ::
        ((encodeV (.nat index)).map payloadFrameTok ++
          ((encodeV (.nat remaining)).map payloadFrameTok ++
            ((encodeV (.list saved)).map payloadFrameTok ++
              (payloadFrameTok .close :: .inl .frameEnd ::
                encodeFrames P frames)))) := by
  simp [encodeFrames, encodeFrame, framePayload, payloadFrameTok_fun, encodeV,
    List.flatMap_cons, List.map_append, List.append_assoc]

theorem vmBoundary_eq_openFold {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List V)
    (frames : List (Frame P)) :
    vmBoundaryStacks P input output env values frames =
      openFoldStacks P input output (encodeValues env) (encodeValues values)
        [] [] [] (encodeFrames P frames) := by
  funext key
  cases key <;> rfl

/-- The whole open-fold-frame microprogram: it clears the environment, reads
the three fields of a fold frame, validates both counters, and leaves
`[remaining, index, saved, result] ++ rest` on the value stack. -/
theorem openFoldFrame_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (current : List V) (result : V) (rest : List V)
    (index remaining : Nat) (saved : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (openFoldFrameProg P)
      (vmBoundaryStacks P input output current (result :: rest)
        (.fold index remaining saved :: frames))
      (openFoldFrameTime current index remaining saved) =
    some (haltCfg (openFoldFrameProg P)
      (vmBoundaryStacks P input output []
        ([.nat remaining, .nat index, .list saved, result] ++ rest) frames)) := by
  have h1 := clearEnv_run P input output current (result :: rest)
    (.fold index remaining saved :: frames)
  rw [vmBoundary_eq_openFold, vmBoundary_eq_openFold, foldFrame_tape] at h1
  have h2 := openFoldHeader_run P input output []
    (encodeValues (result :: rest)) [] [] []
    ((encodeV (.nat index)).map payloadFrameTok ++
      ((encodeV (.nat remaining)).map payloadFrameTok ++
        ((encodeV (.list saved)).map payloadFrameTok ++
          (payloadFrameTok .close :: .inl .frameEnd :: encodeFrames P frames))))
  have h3 := frameValueToValues_run P .restore (.nat index)
    ((encodeV (.nat remaining)).map payloadFrameTok ++
      ((encodeV (.list saved)).map payloadFrameTok ++
        (payloadFrameTok .close :: .inl .frameEnd :: encodeFrames P frames)))
    input output [] (encodeValues (result :: rest)) []
  simp only [scratchRestoreOf, scratchCopyOf, List.append_nil] at h3
  have h4 := natValidateGen_run P index (result :: rest) [] input output []
    ((encodeV (.nat remaining)).map payloadFrameTok ++
      ((encodeV (.list saved)).map payloadFrameTok ++
        (payloadFrameTok .close :: .inl .frameEnd :: encodeFrames P frames)))
  have h5 := moveValueToScratch_run P .restore (.nat index)
    (encodeValues (result :: rest)) input output [] [] []
    ((encodeV (.nat remaining)).map payloadFrameTok ++
      ((encodeV (.list saved)).map payloadFrameTok ++
        (payloadFrameTok .close :: .inl .frameEnd :: encodeFrames P frames)))
  simp only [scratchRestoreOf, scratchCopyOf, List.append_nil] at h5
  have h6 := frameValueToValues_run P .copy (.nat remaining)
    ((encodeV (.list saved)).map payloadFrameTok ++
      (payloadFrameTok .close :: .inl .frameEnd :: encodeFrames P frames))
    input output [] (encodeValues (result :: rest)) (encodeV (.nat index)).reverse
  simp only [scratchRestoreOf, scratchCopyOf, List.append_nil] at h6
  have h7 := natValidateGen_run P remaining (result :: rest) [] input output
    (encodeV (.nat index)).reverse
    ((encodeV (.list saved)).map payloadFrameTok ++
      (payloadFrameTok .close :: .inl .frameEnd :: encodeFrames P frames))
  have h8 := moveValueToScratch_run P .copy (.nat remaining)
    (encodeValues (result :: rest)) input output [] []
    (encodeV (.nat index)).reverse
    ((encodeV (.list saved)).map payloadFrameTok ++
      (payloadFrameTok .close :: .inl .frameEnd :: encodeFrames P frames))
  simp only [scratchRestoreOf, scratchCopyOf, List.append_nil] at h8
  have h9 := savedToRestore_run P saved
    (payloadFrameTok .close :: .inl .frameEnd :: encodeFrames P frames)
    input output [] (encodeValues (result :: rest))
    (encodeV (.nat index)).reverse (encodeV (.nat remaining)).reverse
  have h10 := openFoldFooter_run P input output []
    (encodeValues (result :: rest))
    ((encodeV (.list saved)).reverse ++ (encodeV (.nat index)).reverse)
    (encodeV (.nat remaining)).reverse [] (encodeFrames P frames)
  have h11 := emitScratchRestore_run P
    ((encodeV (.list saved)).reverse ++ (encodeV (.nat index)).reverse)
    input output [] (encodeValues (result :: rest))
    (encodeV (.nat remaining)).reverse [] (encodeFrames P frames)
  have h12 := emitScratchCopy_run P (encodeV (.nat remaining)).reverse
    input output []
    (((encodeV (.list saved)).reverse ++ (encodeV (.nat index)).reverse).reverse ++
      encodeValues (result :: rest))
    [] [] (encodeFrames P frames)
  have hchain := machineRun_seq _ _ _ _ _ h1 (machineRun_seq _ _ _ _ _ h2
    (machineRun_seq _ _ _ _ _ h3 (machineRun_seq _ _ _ _ _ h4
      (machineRun_seq _ _ _ _ _ h5 (machineRun_seq _ _ _ _ _ h6
        (machineRun_seq _ _ _ _ _ h7 (machineRun_seq _ _ _ _ _ h8
          (machineRun_seq _ _ _ _ _ h9 (machineRun_seq _ _ _ _ _ h10
            (machineRun_seq _ _ _ _ _ h11 h12))))))))))
  have hvals : (encodeV (.nat remaining)).reverse.reverse ++
      (((encodeV (.list saved)).reverse ++ (encodeV (.nat index)).reverse).reverse ++
        encodeValues (result :: rest)) =
      encodeValues ([.nat remaining, .nat index, .list saved, result] ++ rest) := by
    simp [encodeValues, List.reverse_append, List.append_assoc]
  rw [hvals] at hchain
  unfold openFoldFrameProg
  rw [vmBoundary_eq_openFold, vmBoundary_eq_openFold, foldFrame_tape]
  convert hchain using 2
  all_goals first
    | (simp only [openFoldFrameTime, List.length_append, List.length_reverse]
       omega)
    | rfl

end RegisterAutomata.PSpace.Lang.Runtime
