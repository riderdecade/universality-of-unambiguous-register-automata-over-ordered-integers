import RegisterAutomata.PSpace.Lang.Runtime.LiftAvoids
import RegisterAutomata.PSpace.Lang.Runtime.FoldFrameBuild
import RegisterAutomata.PSpace.Lang.Runtime.NatPredValueRun
import RegisterAutomata.PSpace.Lang.Runtime.NatSuccValueRun
import RegisterAutomata.PSpace.Lang.Runtime.SwapTopValuesCorrect

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

/-! Part A of a non-final fold iteration: open the fold frame, then compute
`remaining - 1` and `index + 1` and put the index on top. -/

def foldNextManyAProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  (openFoldFrameProg P).seq
    ((natPredValueProg P).seq
      ((swapTopTwoValuesProg P).seq (natSuccValueProg P)))

def foldNextManyATime (current : List V) (index r : Nat) (saved : List V) : Nat :=
  openFoldFrameTime current index (r + 1 + 1) saved +
    (natPredValueTime (r + 1) +
      (swapTopTwoValuesTime (.nat (r + 1)) (.nat index) +
        natSuccValueTime index))

theorem foldNextManyA_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (current : List V) (result : V) (rest : List V)
    (index r : Nat) (saved : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (foldNextManyAProg P)
      (vmBoundaryStacks P input output current (result :: rest)
        (.fold index (r + 1 + 1) saved :: frames))
      (foldNextManyATime current index r saved) =
    some (haltCfg (foldNextManyAProg P)
      (vmBoundaryStacks P input output []
        (.nat (index + 1) :: .nat (r + 1) :: .list saved :: result :: rest)
        frames)) := by
  have h1 := openFoldFrame_run P current result rest index (r + 1 + 1) saved
    input output frames
  have h2 := natPredValue_run P (r + 1)
    ([.nat index, .list saved, result] ++ rest) [] input output frames
  have h3 := swapTopTwoValues_run P (.nat (r + 1)) (.nat index)
    (.list saved :: result :: rest) [] input output frames
  have h4 := natSuccValue_run P index
    (.nat (r + 1) :: .list saved :: result :: rest) [] input output frames
  exact machineRun_seq _ _ _ _ _ h1
    (machineRun_seq _ _ _ _ _ h2 (machineRun_seq _ _ _ _ _ h3 h4))

/-! Part B: build the next fold frame from the three top values without
destroying them. -/

def foldFrameBuildProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  (moveValueToScratchProg P .restore).seq
    ((moveValueToScratchProg P .restore).seq
      ((moveValueToScratchProg P .restore).seq
        ((pushFramesProg P [.inl .frameEnd, payloadFrameTok .close]).seq
          ((emitDupProg P).seq
            (pushFramesProg P [payloadFrameTok .listOpen, .inl .foldTag])))))

def foldFrameBuildTime (i1 r1 : Nat) (saved : List V) : Nat :=
  (encodeV (.nat i1)).length +
    ((encodeV (.nat r1)).length +
      ((encodeV (.list saved)).length +
        (1 + ((((encodeV (.list saved)).reverse ++
            ((encodeV (.nat r1)).reverse ++ (encodeV (.nat i1)).reverse)).length +
              1) + 1))))

theorem foldFrameBuild_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (i1 r1 : Nat) (saved W env : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (foldFrameBuildProg P)
      (vmBoundaryStacks P input output env
        (.nat i1 :: .nat r1 :: .list saved :: W) frames)
      (foldFrameBuildTime i1 r1 saved) =
    some (haltCfg (foldFrameBuildProg P)
      (vmBoundaryStacks P input output env
        (.nat i1 :: .nat r1 :: .list saved :: W)
        (.fold i1 r1 saved :: frames))) := by
  have h1 := moveValueToScratch_run P .restore (.nat i1)
    (encodeValues (.nat r1 :: .list saved :: W)) input output (encodeValues env)
    [] [] (encodeFrames P frames)
  simp only [scratchRestoreOf, scratchCopyOf, List.append_nil] at h1
  have h2 := moveValueToScratch_run P .restore (.nat r1)
    (encodeValues (.list saved :: W)) input output (encodeValues env)
    (encodeV (.nat i1)).reverse [] (encodeFrames P frames)
  simp only [scratchRestoreOf, scratchCopyOf, List.append_nil] at h2
  have h3 := moveValueToScratch_run P .restore (.list saved)
    (encodeValues W) input output (encodeValues env)
    ((encodeV (.nat r1)).reverse ++ (encodeV (.nat i1)).reverse) [] (encodeFrames P frames)
  simp only [scratchRestoreOf, scratchCopyOf, List.append_nil] at h3
  have h4 := pushFrames_run P [.inl .frameEnd, payloadFrameTok .close] input output
    (encodeValues env) (encodeValues W)
    ((encodeV (.list saved)).reverse ++
      ((encodeV (.nat r1)).reverse ++ (encodeV (.nat i1)).reverse))
    [] [] (encodeFrames P frames)
  have h5 := emitDup_run P
    ((encodeV (.list saved)).reverse ++
      ((encodeV (.nat r1)).reverse ++ (encodeV (.nat i1)).reverse))
    input output (encodeValues env) (encodeValues W) [] []
    ([.inl .frameEnd, payloadFrameTok .close].reverse ++ encodeFrames P frames)
  have h6 := pushFrames_run P [payloadFrameTok .listOpen, .inl .foldTag] input output
    (encodeValues env)
    (((encodeV (.list saved)).reverse ++
      ((encodeV (.nat r1)).reverse ++ (encodeV (.nat i1)).reverse)).reverse ++
        encodeValues W)
    [] [] []
    ((((encodeV (.list saved)).reverse ++
      ((encodeV (.nat r1)).reverse ++ (encodeV (.nat i1)).reverse)).reverse.map
        payloadFrameTok) ++
      ([.inl .frameEnd, payloadFrameTok .close].reverse ++ encodeFrames P frames))
  have hchain := machineRun_seq _ _ _ _ _ h1 (machineRun_seq _ _ _ _ _ h2
    (machineRun_seq _ _ _ _ _ h3 (machineRun_seq _ _ _ _ _ h4
      (machineRun_seq _ _ _ _ _ h5 h6))))
  have hvals : ((encodeV (.list saved)).reverse ++
      ((encodeV (.nat r1)).reverse ++ (encodeV (.nat i1)).reverse)).reverse ++
        encodeValues W =
      encodeValues (.nat i1 :: .nat r1 :: .list saved :: W) := by
    simp [encodeValues, List.reverse_append, List.append_assoc]
  have hframes : [payloadFrameTok .listOpen, .inl .foldTag].reverse ++
      ((((encodeV (.list saved)).reverse ++
        ((encodeV (.nat r1)).reverse ++ (encodeV (.nat i1)).reverse)).reverse.map
          payloadFrameTok) ++
        ([.inl .frameEnd, payloadFrameTok .close].reverse ++
          encodeFrames P frames)) =
      encodeFrames P (.fold i1 r1 saved :: frames) := by
    rw [foldFrame_tape]
    simp [List.reverse_append, List.map_append, List.append_assoc,
      payloadFrameTok_fun]
  rw [hvals, hframes] at hchain
  rw [vmBoundary_eq_openFold, vmBoundary_eq_openFold]
  exact hchain

/-! Part C: rebuild the environment `[index + 1, result] ++ saved`. -/

theorem copyUpdate_eq_openFold {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List V)
    (frames : List (Frame P)) (C : List VTok) :
    Function.update (vmBoundaryStacks P input output env values frames)
        VMKey.copy C =
      openFoldStacks P input output (encodeValues env) (encodeValues values)
        [] C [] (encodeFrames P frames) := by
  funext key
  cases key <;> simp [openFoldStacks, vmBoundaryStacks, vmStacks, Function.update] <;> rfl

def foldEnvRebuildProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  (moveValueToScratchProg P .copy).seq
    ((dropTopValueVMProg P).seq
      ((listToEnvProg P).seq
        ((moveValueToEnvProg P).seq
          ((emitScratchProg P .copy).seq (moveValueToEnvProg P)))))

def foldEnvRebuildTime (i1 r1 : Nat) (saved : List V) (result : V) : Nat :=
  (encodeV (.nat i1)).length +
    ((encodeV (.nat r1)).length +
      ((2 * (encodeValues saved).length + 3) +
        ((2 * (encodeV result).length + 1) +
          (((encodeV (.nat i1)).reverse.length + 1) +
            (2 * (encodeV (.nat i1)).length + 1)))))

theorem foldEnvRebuild_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (i1 r1 : Nat) (saved : List V) (result : V) (rest : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    machineRun (foldEnvRebuildProg P)
      (vmBoundaryStacks P input output []
        (.nat i1 :: .nat r1 :: .list saved :: result :: rest) frames)
      (foldEnvRebuildTime i1 r1 saved result) =
    some (haltCfg (foldEnvRebuildProg P)
      (vmBoundaryStacks P input output (.nat i1 :: result :: saved) rest
        frames)) := by
  have c1 := moveValueToScratch_run P .copy (.nat i1)
    (encodeValues (.nat r1 :: .list saved :: result :: rest)) input output
    [] [] [] (encodeFrames P frames)
  simp only [scratchRestoreOf, scratchCopyOf, List.append_nil] at c1
  have c2 := dropTopValueVM_run_copy P (.nat r1)
    (.list saved :: result :: rest) [] input output frames
    (encodeV (.nat i1)).reverse
  rw [copyUpdate_eq_openFold, copyUpdate_eq_openFold] at c2
  have c3 := listToEnv_run P saved (encodeValues (result :: rest)) input output
    [] (encodeV (.nat i1)).reverse (encodeFrames P frames)
  rw [List.append_nil] at c3
  have c4 := moveValueToEnvProg_run_copy P result rest saved input output frames
    (encodeV (.nat i1)).reverse
  rw [copyUpdate_eq_openFold, copyUpdate_eq_openFold] at c4
  have c5 := emitScratchCopy_run P (encodeV (.nat i1)).reverse input output
    (encodeValues (result :: saved)) (encodeValues rest) [] []
    (encodeFrames P frames)
  rw [List.reverse_reverse] at c5
  have c6 := moveValueToEnvProg_run P (.nat i1) rest (result :: saved) input
    output frames
  have hchain := machineRun_seq _ _ _ _ _ c1 (machineRun_seq _ _ _ _ _ c2
    (machineRun_seq _ _ _ _ _ c3 (machineRun_seq _ _ _ _ _ c4
      (machineRun_seq _ _ _ _ _ c5 c6))))
  rw [vmBoundary_eq_openFold, vmBoundary_eq_openFold]
  exact hchain

/-! The whole non-final iteration of a fold. -/

def foldNextManyProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  (foldNextManyAProg P).seq ((foldFrameBuildProg P).seq (foldEnvRebuildProg P))

def foldNextManyTime (current : List V) (result : V) (index r : Nat)
    (saved : List V) : Nat :=
  foldNextManyATime current index r saved +
    (foldFrameBuildTime (index + 1) (r + 1) saved +
      foldEnvRebuildTime (index + 1) (r + 1) saved result)

/-- A fold iteration that is not the last one: the new fold frame
`(index + 1, remaining - 1, saved)` replaces the old one, the environment
becomes `[index + 1, result] ++ saved`, and the result leaves the value stack. -/
theorem foldNextMany_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (current : List V) (result : V) (rest : List V)
    (index r : Nat) (saved : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (foldNextManyProg P)
      (vmBoundaryStacks P input output current (result :: rest)
        (.fold index (r + 1 + 1) saved :: frames))
      (foldNextManyTime current result index r saved) =
    some (haltCfg (foldNextManyProg P)
      (vmBoundaryStacks P input output (.nat (index + 1) :: result :: saved)
        rest (.fold (index + 1) (r + 1) saved :: frames))) :=
  machineRun_seq _ _ _ _ _
    (foldNextManyA_run P current result rest index r saved input output frames)
    (machineRun_seq _ _ _ _ _
      (foldFrameBuild_run P (index + 1) (r + 1) saved (result :: rest) []
        input output frames)
      (foldEnvRebuild_run P (index + 1) (r + 1) saved result rest input output
        (.fold (index + 1) (r + 1) saved :: frames)))

end RegisterAutomata.PSpace.Lang.Runtime
