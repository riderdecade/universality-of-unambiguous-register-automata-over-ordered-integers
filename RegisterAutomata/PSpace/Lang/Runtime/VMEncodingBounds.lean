import RegisterAutomata.PSpace.Lang.Runtime.VMDataRefinement
import RegisterAutomata.PSpace.Lang.Runtime.SimulationSpace

namespace RegisterAutomata.PSpace.Lang.Runtime

open RegisterAutomata.PSpace.Machine

private theorem binaryWidth_le_size_add_one (n : Nat) :
    BinaryBudget.width n <= n.size + 1 := by
  unfold BinaryBudget.width
  by_cases hn : n = 0
  · subst n
    simp
  · have hsize : n.size ≠ 0 := by
      exact (Nat.size_eq_zero.not.mpr hn)
    have hlog : Nat.log 2 n < n.size :=
      Nat.log_lt_of_lt_pow' hsize (Nat.lt_size_self n)
    omega

mutual

theorem encodeV_length_le_size (v : V) :
    (encodeV v).length <= 5 * V.size v := by
  cases v with
  | nat n =>
      rw [encodeV_nat_length]
      have hwidth := binaryWidth_le_size_add_one n
      simp only [V.size]
      omega
  | list xs =>
      rw [encodeV_list_length]
      have hxs := encodedValuesSize_le_valuesSize xs
      simp only [V.size]
      change encodedValuesSize xs + 2 <=
        5 * (2 + valuesSize xs)
      omega

theorem encodedValuesSize_le_valuesSize (xs : List V) :
    encodedValuesSize xs <= 5 * valuesSize xs := by
  cases xs with
  | nil => rfl
  | cons v vs =>
      have hv := encodeV_length_le_size v
      have hvs := encodedValuesSize_le_valuesSize vs
      change (encodeV v).length + encodedValuesSize vs <=
        5 * (V.size v + valuesSize vs)
      omega

end

private theorem encodeFrame_call_length {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (returnPC : PC P) (savedEnv : List V) :
    (encodeFrame P (.call returnPC savedEnv)).length =
      encodedValuesSize savedEnv + 5 := by
  simp only [encodeFrame, List.length_cons, List.length_append]
  change
    (List.map (fun tok => (Sum.inr (Sum.inr tok) : FrameTok P))
      (encodeV (.list savedEnv))).length + 1 + 2 =
        encodedValuesSize savedEnv + 5
  simp

private theorem encodeFrame_let_length {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (savedEnv : List V) :
    (encodeFrame P (.letE savedEnv)).length =
      encodedValuesSize savedEnv + 4 := by
  simp only [encodeFrame, List.length_cons, List.length_append]
  change
    (List.map (fun tok => (Sum.inr (Sum.inr tok) : FrameTok P))
      (encodeV (.list savedEnv))).length + 1 + 1 =
        encodedValuesSize savedEnv + 4
  simp

private theorem encodeFrame_fold_length {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (index remaining : Nat)
    (savedEnv : List V) :
    (encodeFrame P (.fold index remaining savedEnv)).length =
      (encodeV (.nat index)).length + (encodeV (.nat remaining)).length +
        encodedValuesSize savedEnv + 6 := by
  simp only [encodeFrame, List.length_cons, List.length_append]
  change
    (List.map (fun tok => (Sum.inr (Sum.inr tok) : FrameTok P))
      (encodeV (.list [.nat index, .nat remaining, .list savedEnv]))).length +
        1 + 1 = _
  simp [encodedValuesSize]
  omega

theorem encodeFrame_length_le_logicalSize {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (frame : Frame P) :
    (encodeFrame P frame).length <= 6 * frame.logicalSize := by
  cases frame with
  | call returnPC savedEnv =>
      rw [encodeFrame_call_length]
      have henv := encodedValuesSize_le_valuesSize savedEnv
      simp only [Frame.logicalSize_call, savedFrameSize, frameSize]
      omega
  | letE savedEnv =>
      rw [encodeFrame_let_length]
      have henv := encodedValuesSize_le_valuesSize savedEnv
      simp only [Frame.logicalSize_letE, savedFrameSize, frameSize]
      omega
  | fold index remaining savedEnv =>
      rw [encodeFrame_fold_length]
      have hindex := encodeV_length_le_size (.nat index)
      have hremaining := encodeV_length_le_size (.nat remaining)
      have henv := encodedValuesSize_le_valuesSize savedEnv
      simp only [V.size] at hindex hremaining
      simp only [Frame.logicalSize_fold, foldFrameSize, savedFrameSize, frameSize,
        V.size]
      omega

theorem encodedFramesSize_le_framesSize {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (frames : List (Frame P)) :
    encodedFramesSize P frames <= 6 * framesSize frames := by
  induction frames with
  | nil => rfl
  | cons frame frames ih =>
      have hframe := encodeFrame_length_le_logicalSize P frame
      change (encodeFrame P frame).length + encodedFramesSize P frames <=
        6 * (frame.logicalSize + framesSize frames)
      omega

theorem dataBoundary_total_le_logicalSize {F : Type} [Fintype F]
    [DecidableEq F] {P : Program F} {input output : List Bool} {s : State P}
    {encoded : Stacks (vmLayout P)}
    (h : DataBoundary P input output s encoded) :
    total (vmLayout P) encoded <=
      6 * (s.logicalSize + input.length + output.length) := by
  rw [dataBoundary_total h]
  have henv := encodedValuesSize_le_valuesSize s.env
  have hvalues := encodedValuesSize_le_valuesSize s.values
  have hframes := encodedFramesSize_le_framesSize P s.frames
  simp only [State.logicalSize, frameSize]
  omega

theorem vmBoundaryStacks_total_le_logicalSize {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (input output : List Bool) (s : State P) :
    total (vmLayout P)
        (vmBoundaryStacks P input output s.env s.values s.frames) <=
      6 * (s.logicalSize + input.length + output.length) := by
  exact dataBoundary_total_le_logicalSize (dataBoundary_canonical P input output s)

end RegisterAutomata.PSpace.Lang.Runtime
