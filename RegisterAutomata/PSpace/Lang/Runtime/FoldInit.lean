import RegisterAutomata.PSpace.Lang.Runtime.FoldInitMicros
import RegisterAutomata.PSpace.Lang.Runtime.FoldNextMany
import RegisterAutomata.PSpace.Machine.Cond
import RegisterAutomata.PSpace.Machine.SeqK
import RegisterAutomata.PSpace.Lang.Runtime.NatValueClassifyCorrect
import RegisterAutomata.PSpace.Lang.Runtime.SwapTopValuesCorrect

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

/-- `foldInit` with a non-zero count, assuming the count is on top of the value
stack and the initial accumulator below it: build the fold frame
`(0, count, env)` from the environment, then set the environment to
`[0, init] ++ env`. -/
def foldInitNonzeroProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  (envToScratchProg P).seq
    ((pushFramesProg P [.inl .frameEnd, payloadFrameTok .close,
        payloadFrameTok .close]).seq
      ((emitDupEnvProg P).seq
        ((pushFramesProg P [payloadFrameTok .listOpen]).seq
          ((moveValueToScratchProg P .restore).seq
            ((emitToFramesProg P).seq
              ((pushFramesProg P
                  (((encodeV (.nat 0)).map payloadFrameTok).reverse ++
                    [payloadFrameTok .listOpen, .inl .foldTag])).seq
                ((moveValueToEnvProg P).seq
                  ((pushLitVMProg P (.nat 0)).seq
                    (moveValueToEnvProg P)))))))))

def foldInitNonzeroTime (count : Nat) (env : List V) (init : V) : Nat :=
  ((encodeValues env).length + 1) +
    (1 + (((encodeValues env).reverse.length + 1) +
      (1 + ((encodeV (.nat count)).length +
        (((encodeV (.nat count)).reverse.length + 1) +
          (1 + ((2 * (encodeV init).length + 1) +
            (((encodeV (.nat 0)).length + 1) +
              (2 * (encodeV (.nat 0)).length + 1)))))))))

theorem foldInitNonzero_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (count : Nat) (init : V) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    machineRun (foldInitNonzeroProg P)
      (vmBoundaryStacks P input output env (.nat count :: init :: rest) frames)
      (foldInitNonzeroTime count env init) =
    some (haltCfg (foldInitNonzeroProg P)
      (vmBoundaryStacks P input output (.nat 0 :: init :: env) rest
        (.fold 0 count env :: frames))) := by
  have h1 := envToScratch_run P (encodeValues env) input output
    (encodeValues (.nat count :: init :: rest)) [] [] [] (encodeFrames P frames)
  rw [List.append_nil] at h1
  have h2 := pushFrames_run P
    [.inl .frameEnd, payloadFrameTok .close, payloadFrameTok .close] input output
    [] (encodeValues (.nat count :: init :: rest)) (encodeValues env).reverse [] []
    (encodeFrames P frames)
  have h3 := emitDupEnv_run P (encodeValues env).reverse input output []
    (encodeValues (.nat count :: init :: rest)) [] []
    ([.inl .frameEnd, payloadFrameTok .close, payloadFrameTok .close].reverse ++
      encodeFrames P frames)
  simp only [List.reverse_reverse, List.append_nil] at h3
  have h4 := pushFrames_run P [payloadFrameTok .listOpen] input output
    (encodeValues env) (encodeValues (.nat count :: init :: rest)) [] [] []
    ((encodeValues env).map payloadFrameTok ++
      ([.inl .frameEnd, payloadFrameTok .close, payloadFrameTok .close].reverse ++
        encodeFrames P frames))
  have h5 := moveValueToScratch_run P .restore (.nat count)
    (encodeValues (init :: rest)) input output (encodeValues env) [] []
    ([payloadFrameTok .listOpen].reverse ++
      ((encodeValues env).map payloadFrameTok ++
        ([.inl .frameEnd, payloadFrameTok .close, payloadFrameTok .close].reverse ++
          encodeFrames P frames)))
  simp only [scratchRestoreOf, scratchCopyOf, List.append_nil] at h5
  have h6 := emitToFrames_run P (encodeV (.nat count)).reverse input output
    (encodeValues env) (encodeValues (init :: rest)) [] []
    ([payloadFrameTok .listOpen].reverse ++
      ((encodeValues env).map payloadFrameTok ++
        ([.inl .frameEnd, payloadFrameTok .close, payloadFrameTok .close].reverse ++
          encodeFrames P frames)))
  simp only [List.reverse_reverse] at h6
  have h7 := pushFrames_run P
    (((encodeV (.nat 0)).map payloadFrameTok).reverse ++
      [payloadFrameTok .listOpen, .inl .foldTag]) input output (encodeValues env)
    (encodeValues (init :: rest)) [] [] []
    ((encodeV (.nat count)).map payloadFrameTok ++
      ([payloadFrameTok .listOpen].reverse ++
        ((encodeValues env).map payloadFrameTok ++
          ([.inl .frameEnd, payloadFrameTok .close, payloadFrameTok .close].reverse ++
            encodeFrames P frames))))
  have hframes :
      (((encodeV (.nat 0)).map payloadFrameTok).reverse ++
        [payloadFrameTok .listOpen, .inl .foldTag]).reverse ++
      ((encodeV (.nat count)).map payloadFrameTok ++
        ([payloadFrameTok .listOpen].reverse ++
          ((encodeValues env).map payloadFrameTok ++
            ([.inl .frameEnd, payloadFrameTok .close, payloadFrameTok .close].reverse ++
              encodeFrames P frames)))) =
      encodeFrames P (.fold 0 count env :: frames) := by
    rw [foldFrame_tape]
    simp [encodeV, encodeValues, List.reverse_append, List.map_append,
      List.append_assoc, payloadFrameTok_fun]
  rw [hframes] at h7
  have h8 := moveValueToEnvProg_run P init rest env input output
    (.fold 0 count env :: frames)
  have h9 := pushLitVM_run P (.nat 0) rest (init :: env) input output
    (.fold 0 count env :: frames)
  have h10 := moveValueToEnvProg_run P (.nat 0) rest (init :: env) input output
    (.fold 0 count env :: frames)
  rw [vmBoundary_eq_openFold, vmBoundary_eq_openFold] at h8 h9 h10
  have hchain := machineRun_seq _ _ _ _ _ h1 (machineRun_seq _ _ _ _ _ h2
    (machineRun_seq _ _ _ _ _ h3 (machineRun_seq _ _ _ _ _ h4
      (machineRun_seq _ _ _ _ _ h5 (machineRun_seq _ _ _ _ _ h6
        (machineRun_seq _ _ _ _ _ h7 (machineRun_seq _ _ _ _ _ h8
          (machineRun_seq _ _ _ _ _ h9 h10))))))))
  rw [vmBoundary_eq_openFold, vmBoundary_eq_openFold]
  exact hchain

/-- The whole `foldInit` microprogram: bring the count to the top, classify it,
and either drop it (zero iterations) or start the loop. -/
def foldInitProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  (swapTopTwoValuesProg P).seqK
    ((natValueClassifyProg P).cond (fun v => decide (v.result = .zero))
      (dropTopValueVMProg P) (foldInitNonzeroProg P))

def foldInitZeroTime (init : V) : Nat :=
  swapTopTwoValuesTime init (.nat 0) +
    (natValueClassifyTime 0 + (encodeV (.nat 0)).length)

def foldInitPosTime (c : Nat) (init : V) (env : List V) : Nat :=
  swapTopTwoValuesTime init (.nat (c + 1)) +
    (natValueClassifyTime (c + 1) + foldInitNonzeroTime (c + 1) env init)

theorem foldInitZero_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (init : V) (rest env : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (foldInitProg P)
      (vmBoundaryStacks P input output env (init :: .nat 0 :: rest) frames)
      (foldInitZeroTime init) =
    some { l := none,
           var := .inr (.inr (.inl (dropTopValueVMProg P).initial)),
           stk := vmBoundaryStacks P input output env (init :: rest) frames } := by
  have h1 := swapTopTwoValues_run P init (.nat 0) rest env input output frames
  have hc := natValueClassify_run P 0 (init :: rest) env input output frames
  have hd := dropTopValueVM_run P (.nat 0) (init :: rest) env input output frames
  exact machineRun_seqK _ _ _ _ _ rfl h1
    (machineRun_cond_pos _ _ _ _ _ _ _ rfl hc
      (by simp [natValueClassifySuccessCfg, natClassOf]) hd)

theorem foldInitPos_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (c : Nat) (init : V) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    machineRun (foldInitProg P)
      (vmBoundaryStacks P input output env (init :: .nat (c + 1) :: rest) frames)
      (foldInitPosTime c init env) =
    some { l := none,
           var := .inr (.inr (.inr (foldInitNonzeroProg P).initial)),
           stk := vmBoundaryStacks P input output (.nat 0 :: init :: env) rest
             (.fold 0 (c + 1) env :: frames) } := by
  have h1 := swapTopTwoValues_run P init (.nat (c + 1)) rest env input output
    frames
  have hc := natValueClassify_run P (c + 1) (init :: rest) env input output
    frames
  have hn := foldInitNonzero_run P (c + 1) init rest env input output frames
  exact machineRun_seqK _ _ _ _ _ rfl h1
    (machineRun_cond_neg _ _ _ _ _ _ _ rfl hc
      (by by_cases hc0 : c = 0 <;>
        simp [natValueClassifySuccessCfg, natClassOf, hc0]) hn)

end RegisterAutomata.PSpace.Lang.Runtime
