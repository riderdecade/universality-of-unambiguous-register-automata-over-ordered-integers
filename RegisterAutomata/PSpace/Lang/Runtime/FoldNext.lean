import RegisterAutomata.PSpace.Lang.Runtime.FoldInit

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

def foldNextOneTailProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  (dropTopValueVMProg P).seq ((dropTopValueVMProg P).seq (listToEnvProg P))

def foldNextManyTailProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  (natPredValueProg P).seq
    ((swapTopTwoValuesProg P).seq
      ((natSuccValueProg P).seq
        ((foldFrameBuildProg P).seq (foldEnvRebuildProg P))))

/-- The whole `foldNext` microprogram: open the fold frame, classify the
remaining count, and finish the fold (count 1) or iterate again. -/
def foldNextProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  (openFoldFrameProg P).seqK
    ((natValueClassifyProg P).cond (fun v => decide (v.result = .one))
      (foldNextOneTailProg P) (foldNextManyTailProg P))

def foldNextOneTailTime (index : Nat) (saved : List V) : Nat :=
  (encodeV (.nat 1)).length +
    ((encodeV (.nat index)).length + (2 * (encodeValues saved).length + 3))

def foldNextManyTailTime (result : V) (index r : Nat) (saved : List V) : Nat :=
  natPredValueTime (r + 1) +
    (swapTopTwoValuesTime (.nat (r + 1)) (.nat index) +
      (natSuccValueTime index +
        (foldFrameBuildTime (index + 1) (r + 1) saved +
          foldEnvRebuildTime (index + 1) (r + 1) saved result)))

def foldNextOneTime (current : List V) (index : Nat) (saved : List V) : Nat :=
  openFoldFrameTime current index 1 saved +
    (natValueClassifyTime 1 + foldNextOneTailTime index saved)

def foldNextManyTime' (current : List V) (result : V) (index r : Nat)
    (saved : List V) : Nat :=
  openFoldFrameTime current index (r + 1 + 1) saved +
    (natValueClassifyTime (r + 1 + 1) + foldNextManyTailTime result index r saved)

theorem foldNextFinal_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (current : List V) (result : V) (rest : List V)
    (index : Nat) (saved : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (foldNextProg P)
      (vmBoundaryStacks P input output current (result :: rest)
        (.fold index 1 saved :: frames))
      (foldNextOneTime current index saved) =
    some { l := none,
           var := .inr (.inr (.inl (foldNextOneTailProg P).initial)),
           stk := vmBoundaryStacks P input output saved (result :: rest) frames } := by
  have h1 := openFoldFrame_run P current result rest index 1 saved input output
    frames
  have hc := natValueClassify_run P 1
    ([.nat index, .list saved, result] ++ rest) [] input output frames
  have h2 := dropTopValueVM_run P (.nat 1)
    (.nat index :: .list saved :: result :: rest) [] input output frames
  have h3 := dropTopValueVM_run P (.nat index)
    (.list saved :: result :: rest) [] input output frames
  have h4 : machineRun (listToEnvProg P)
      (vmBoundaryStacks P input output [] (.list saved :: result :: rest) frames)
      (2 * (encodeValues saved).length + 3) =
      some (haltCfg (listToEnvProg P)
        (vmBoundaryStacks P input output saved (result :: rest) frames)) := by
    have h := listToEnv_run P saved (encodeValues (result :: rest)) input output
      [] [] (encodeFrames P frames)
    rw [List.append_nil] at h
    rw [vmBoundary_eq_openFold, vmBoundary_eq_openFold]
    exact h
  exact machineRun_seqK _ _ _ _ _ rfl h1
    (machineRun_cond_pos _ _ _ _ _ _ _ rfl hc
      (by simp [natValueClassifySuccessCfg, natClassOf])
      (machineRun_seq _ _ _ _ _ h2 (machineRun_seq _ _ _ _ _ h3 h4)))

theorem foldNextIter_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (current : List V) (result : V) (rest : List V)
    (index r : Nat) (saved : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (foldNextProg P)
      (vmBoundaryStacks P input output current (result :: rest)
        (.fold index (r + 1 + 1) saved :: frames))
      (foldNextManyTime' current result index r saved) =
    some { l := none,
           var := .inr (.inr (.inr (foldNextManyTailProg P).initial)),
           stk := vmBoundaryStacks P input output (.nat (index + 1) :: result :: saved)
             rest (.fold (index + 1) (r + 1) saved :: frames) } := by
  have h1 := openFoldFrame_run P current result rest index (r + 1 + 1) saved
    input output frames
  have hc := natValueClassify_run P (r + 1 + 1)
    ([.nat index, .list saved, result] ++ rest) [] input output frames
  have h2 := natPredValue_run P (r + 1)
    ([.nat index, .list saved, result] ++ rest) [] input output frames
  have h3 := swapTopTwoValues_run P (.nat (r + 1)) (.nat index)
    (.list saved :: result :: rest) [] input output frames
  have h4 := natSuccValue_run P index
    (.nat (r + 1) :: .list saved :: result :: rest) [] input output frames
  have hB := foldFrameBuild_run P (index + 1) (r + 1) saved (result :: rest) []
    input output frames
  have hC := foldEnvRebuild_run P (index + 1) (r + 1) saved result rest input
    output (.fold (index + 1) (r + 1) saved :: frames)
  exact machineRun_seqK _ _ _ _ _ rfl h1
    (machineRun_cond_neg _ _ _ _ _ _ _ rfl hc
      (by simp [natValueClassifySuccessCfg, natClassOf])
      (machineRun_seq _ _ _ _ _ h2 (machineRun_seq _ _ _ _ _ h3
        (machineRun_seq _ _ _ _ _ h4 (machineRun_seq _ _ _ _ _ hB hC)))))

end RegisterAutomata.PSpace.Lang.Runtime
