import RegisterAutomata.PSpace.Lang.Runtime.FiniteStepRefinement
import RegisterAutomata.PSpace.Lang.Runtime.SimulationSpace
import RegisterAutomata.PSpace.Lang.Runtime.VMEncodingBounds
import RegisterAutomata.PSpace.Lang.Runtime.InstallArgs

namespace RegisterAutomata.PSpace.Lang.Runtime

theorem lenV_le (v : V) : (encodeV v).length ≤ 5 * V.size v :=
  encodeV_length_le_size v

theorem lenVlist_le (xs : List V) :
    (encodeV (.list xs)).length ≤ 5 * valuesSize xs + 10 := by
  rw [encodeV_list_length]
  have := encodedValuesSize_le_valuesSize xs
  omega

theorem encodedValuesSize_nil : encodedValuesSize [] = 0 := by
  simp [encodedValuesSize]

@[simp] theorem size_list (xs : List V) : V.size (.list xs) = 2 + valuesSize xs := by
  simp [V.size, valuesSize]

theorem valuesSize_ge_length (xs : List V) : xs.length ≤ valuesSize xs := by
  induction xs with
  | nil => simp
  | cons v vs ih =>
      have h : 1 ≤ V.size v := by
        cases v <;> simp [V.size] <;> omega
      simp only [List.length_cons, valuesSize_cons]
      omega

theorem moveArgSum (args : List V) :
    (args.map moveArgTime).sum = 2 * encodedValuesSize args + args.length := by
  induction args with
  | nil => simp [encodedValuesSize]
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, ih, moveArgTime, List.length_cons]
      have : encodedValuesSize (a :: as) = (encodeV a).length + encodedValuesSize as := by
        simp [encodedValuesSize]
      omega

macro "tb" : tactic =>
  `(tactic| (simp only [State.logicalSize, frameSize, savedFrameSize, foldFrameSize,
      valuesSize_cons, valuesSize_nil, valuesSize_append, valuesSize_reverse,
      framesSize_cons, framesSize_nil, Frame.logicalSize_call,
      Frame.logicalSize_letE, Frame.logicalSize_fold, size_list,
      encodeValues_length, List.length_reverse, List.length_append,
      List.length_cons, List.length_nil, List.map_nil, List.sum_nil,
      enterLetTime, restoreLetFrameTime, restoreCallFrameTime, callEntryTime,
      saveCallFrameTime, installArgsTime, moveArgSum, swapTopTwoValuesTime,
      natValueClassifyTime, natPredValueTime, natSuccValueTime,
      foldInitZeroTime, foldInitPosTime, foldInitNonzeroTime, foldNextOneTime,
      foldNextOneTailTime, foldNextManyTime', foldNextManyTailTime,
      openFoldFrameTime, foldFrameBuildTime, foldEnvRebuildTime,
      applyTailNonemptyTime, applyTailEmptyTime, applyHeadTime, applyConsTime,
      applyAddOneTime, applySubOneZeroTime, applySubOneSuccTime,
      applyEqZeroZeroTime, applyEqZeroPosTime, applyPredZeroTime,
      applyPredSuccTime, applyIsZeroZeroTime, applyIsZeroPosTime,
      encodedValuesSize_nil] <;>
    first | (split_ifs <;> omega) | omega))

/-- Every finite macro takes time linear in the logical sizes of its two end
states. -/
theorem FiniteSupportedStep.time_le {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {s n : State P} {t : Nat}
    (h : FiniteSupportedStep P s n t) :
    t ≤ 1000 * (s.logicalSize + n.logicalSize) := by
  cases h with
  | pushLit pc next value values env frames hfetch hnext =>
      have := lenV_le value
      tb
  | jump pc next offset values env frames hfetch hnext => tb
  | branch pc next falseOffset b rest env frames hfetch hnext => tb
  | topRet pc values env hfetch => tb
  | load pc next pre value suffix values frames hfetch hnext =>
      have h1 := lenV_le value
      have h2 := encodedValuesSize_le_valuesSize pre
      tb
  | applyNil pc next values env frames hfetch hnext =>
      have h1 := lenVlist_le ([] : List V)
      have h2 : valuesSize ([] : List V) = 0 := rfl
      tb
  | applyIsNil pc next xs rest env frames hfetch hnext =>
      have h1 := lenVlist_le xs
      have h2 := lenV_le (V.nat (if xs.isEmpty then 1 else 0))
      tb
  | enterLet pc next value tail env frames hfetch hnext =>
      have h1 := lenV_le value
      have h2 := encodedValuesSize_le_valuesSize env
      tb
  | exitLet pc next current saved values frames hfetch hnext =>
      have h1 := encodedValuesSize_le_valuesSize current
      have h2 := encodedValuesSize_le_valuesSize saved
      tb
  | call pc returnPC fn arity args rest oldEnv frames hlength hfetch hreturn harity =>
      have h1 := encodedValuesSize_le_valuesSize oldEnv
      have h2 := encodedValuesSize_le_valuesSize args
      have h3 := valuesSize_ge_length args
      tb
  | ret pc returnPC current saved values frames hfetch =>
      have h1 := encodedValuesSize_le_valuesSize current
      have h2 := encodedValuesSize_le_valuesSize saved
      tb
  | foldInitZero pc next e init rest env frames hfetch hnext =>
      have h1 := lenV_le init
      have h2 := lenV_le (V.nat 0)
      tb
  | foldInitPos pc next e c init rest env frames hfetch hnext =>
      have h1 := lenV_le init
      have h2 := lenV_le (V.nat (c + 1))
      have h3 := lenV_le (V.nat 0)
      have h4 := encodedValuesSize_le_valuesSize env
      tb
  | foldNextFinal pc next b current result rest index saved frames hfetch hnext =>
      have h1 := lenV_le (V.nat index)
      have h2 := lenV_le (V.nat 1)
      have h3 := lenVlist_le saved
      have h4 := encodedValuesSize_le_valuesSize current
      have h5 := encodedValuesSize_le_valuesSize saved
      tb
  | foldNextIter pc next b current result rest index r saved frames hfetch hnext =>
      have h1 := lenV_le (V.nat index)
      have h2 := lenV_le (V.nat (index + 1))
      have h3 := lenV_le (V.nat (r + 1))
      have h4 := lenV_le (V.nat (r + 1 + 1))
      have h5 := lenV_le result
      have h6 := lenVlist_le saved
      have h7 := encodedValuesSize_le_valuesSize current
      have h8 := encodedValuesSize_le_valuesSize saved
      tb
  | applyTailNonempty pc next a xs rest env frames hfetch hnext =>
      have := lenV_le a
      tb
  | applyTailEmpty pc next rest env frames hfetch hnext => tb
  | applyHead pc next a xs rest env frames hfetch hnext =>
      have h1 := lenV_le a
      have h2 := encodedValuesSize_le_valuesSize xs
      tb
  | applyCons pc next a xs rest env frames hfetch hnext =>
      have h1 := lenV_le a
      have h2 := lenVlist_le xs
      tb
  | applyAddOne pc next n rest env frames hfetch hnext =>
      have h1 := lenV_le (V.nat 1)
      have h2 := lenV_le (V.nat n)
      have h3 := lenV_le (V.nat (n + 1))
      tb
  | applySubOneZero pc next rest env frames hfetch hnext =>
      have h1 := lenV_le (V.nat 1)
      have h2 := lenV_le (V.nat 0)
      tb
  | applySubOneSucc pc next m rest env frames hfetch hnext =>
      have h1 := lenV_le (V.nat 1)
      have h2 := lenV_le (V.nat (m + 1))
      have h3 := lenV_le (V.nat m)
      tb
  | applyEqZeroZero pc next rest env frames hfetch hnext =>
      have h1 := lenV_le (V.nat 0)
      have h2 := lenV_le (V.nat 1)
      tb
  | applyEqZeroPos pc next m rest env frames hfetch hnext =>
      have h1 := lenV_le (V.nat 0)
      have h2 := lenV_le (V.nat (m + 1))
      tb
  | applySucc pc next n rest env frames hfetch hnext =>
      have h1 := lenV_le (V.nat n)
      have h2 := lenV_le (V.nat (n + 1))
      tb
  | applyPredZero pc next rest env frames hfetch hnext =>
      have h1 := lenV_le (V.nat 0)
      tb
  | applyPredSucc pc next m rest env frames hfetch hnext =>
      have h1 := lenV_le (V.nat (m + 1))
      have h2 := lenV_le (V.nat m)
      tb
  | applyIsZeroZero pc next rest env frames hfetch hnext =>
      have h1 := lenV_le (V.nat 0)
      have h2 := lenV_le (V.nat 1)
      tb
  | applyIsZeroPos pc next m rest env frames hfetch hnext =>
      have h1 := lenV_le (V.nat (m + 1))
      have h2 := lenV_le (V.nat 0)
      tb

end RegisterAutomata.PSpace.Lang.Runtime
