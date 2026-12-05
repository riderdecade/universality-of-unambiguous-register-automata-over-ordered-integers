import RegisterAutomata.PSpace.Lang.Runtime.VM
import RegisterAutomata.PSpace.Lang.Runtime.DataEncoding

namespace RegisterAutomata.PSpace.Lang.Runtime

open RegisterAutomata.PSpace.Machine

inductive FrameTag
  | callTag
  | letTag
  | foldTag
  | frameEnd
  deriving Fintype, DecidableEq

abbrev FrameTok {F : Type} [Fintype F] [DecidableEq F] (P : Program F) :=
  FrameTag ⊕ (PC P ⊕ VTok)

def framePayload {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (value : V) : List (FrameTok P) :=
  (encodeV value).map fun tok => .inr (.inr tok)

def encodeFrame {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Frame P → List (FrameTok P)
  | .call returnPC savedEnv =>
      .inl .callTag :: .inr (.inl returnPC) ::
        (framePayload P (.list savedEnv) ++ [.inl .frameEnd])
  | .letE savedEnv =>
      .inl .letTag :: (framePayload P (.list savedEnv) ++ [.inl .frameEnd])
  | .fold index remaining savedEnv =>
      .inl .foldTag ::
        (framePayload P (.list [.nat index, .nat remaining, .list savedEnv]) ++
          [.inl .frameEnd])

private def takeFrameData {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} : List (FrameTok P) → Option (List VTok × List (FrameTok P))
  | .inl .frameEnd :: tail => some ([], tail)
  | .inr (.inr tok) :: rest => do
      let (tokens, tail) ← takeFrameData rest
      return (tok :: tokens, tail)
  | _ => none

private def decodeFramePayload {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (tokens : List (FrameTok P)) :
    Option (V × List (FrameTok P)) := do
  let (payload, tail) ← takeFrameData tokens
  let (value, rest) ← decodeV payload
  if rest.isEmpty then return (value, tail) else none

def decodeFrame {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : List (FrameTok P) → Option (Frame P × List (FrameTok P))
  | .inl .callTag :: .inr (.inl returnPC) :: tokens => do
      let (value, tail) ← decodeFramePayload tokens
      match value with
      | .list savedEnv => return (.call returnPC savedEnv, tail)
      | _ => none
  | .inl .letTag :: tokens => do
      let (value, tail) ← decodeFramePayload tokens
      match value with
      | .list savedEnv => return (.letE savedEnv, tail)
      | _ => none
  | .inl .foldTag :: tokens => do
      let (value, tail) ← decodeFramePayload tokens
      match value with
      | .list [.nat index, .nat remaining, .list savedEnv] =>
          return (.fold index remaining savedEnv, tail)
      | _ => none
  | _ => none

private theorem takeFrameData_payload {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (tokens : List VTok) (tail : List (FrameTok P)) :
    takeFrameData (tokens.map (fun tok => .inr (.inr tok)) ++
      .inl .frameEnd :: tail) =
      some (tokens, tail) := by
  induction tokens with
  | nil => rfl
  | cons token tokens ih => simp [takeFrameData, ih]

private theorem decodeFramePayload_encode {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (value : V) (tail : List (FrameTok P)) :
    decodeFramePayload (framePayload P value ++ .inl .frameEnd :: tail) =
      some (value, tail) := by
  unfold decodeFramePayload framePayload
  rw [takeFrameData_payload]
  have hdecode : decodeV (encodeV value) = some (value, []) := by
    simpa using decodeV_encode value []
  simp [hdecode]

@[simp] theorem decodeFrame_encode {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (frame : Frame P) (tail : List (FrameTok P)) :
    decodeFrame P (encodeFrame P frame ++ tail) = some (frame, tail) := by
  cases frame <;>
    simp [encodeFrame, decodeFrame, decodeFramePayload_encode]

theorem encodeFrame_injective {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Function.Injective (encodeFrame P) := by
  intro left right h
  have hl := decodeFrame_encode P left []
  have hr := decodeFrame_encode P right []
  rw [h, hr] at hl
  exact (Prod.mk.inj (Option.some.inj hl)).1.symm

def encodeFrames {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (frames : List (Frame P)) : List (FrameTok P) :=
  frames.flatMap (encodeFrame P)

def encodedFramesSize {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (frames : List (Frame P)) : Nat :=
  (frames.map fun frame => (encodeFrame P frame).length).sum

theorem encodeFrames_append {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (left right : List (Frame P)) :
    encodeFrames P (left ++ right) = encodeFrames P left ++ encodeFrames P right := by
  simp [encodeFrames, List.flatMap_append]

@[simp] theorem encodeFrames_length {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (frames : List (Frame P)) :
    (encodeFrames P frames).length = encodedFramesSize P frames := by
  simp [encodeFrames, encodedFramesSize, List.length_flatMap]

theorem encodeFrames_injective {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Function.Injective (encodeFrames P) := by
  intro left
  induction left with
  | nil =>
      intro right h
      cases right with
      | nil => rfl
      | cons frame frames =>
          cases frame <;> simp [encodeFrames, encodeFrame] at h
  | cons frame frames ih =>
      intro right h
      cases right with
      | nil =>
          cases frame <;> simp [encodeFrames, encodeFrame] at h
      | cons other others =>
          have hleft := decodeFrame_encode P frame (encodeFrames P frames)
          have hright := decodeFrame_encode P other (encodeFrames P others)
          have hconcat :
              encodeFrame P frame ++ encodeFrames P frames =
                encodeFrame P other ++ encodeFrames P others := by
            simpa [encodeFrames] using h
          rw [hconcat, hright] at hleft
          have hpairs := Prod.mk.inj (Option.some.inj hleft)
          have hframe : frame = other := hpairs.1.symm
          have hrest : encodeFrames P frames = encodeFrames P others := hpairs.2.symm
          subst other
          rw [ih hrest]

inductive VMKey
  | input
  | output
  | env
  | values
  | restore
  | copy
  | depth
  | frames
  deriving Fintype, DecidableEq

abbrev VMKey.Alphabet {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : VMKey → Type
  | .input | .output => Bool
  | .env | .values | .restore | .copy => VTok
  | .depth => Unit
  | .frames => FrameTok P

instance {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (key : VMKey) : Fintype (VMKey.Alphabet P key) := by
  cases key <;> simp [VMKey.Alphabet] <;> infer_instance

instance {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (key : VMKey) : DecidableEq (VMKey.Alphabet P key) := by
  cases key <;> simp [VMKey.Alphabet] <;> infer_instance

def vmLayout {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Layout where
  K := VMKey
  Γ := VMKey.Alphabet P
  k₀ := .input
  k₁ := .output

def vmStacks {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env values restore copy : List V) (depth : Nat) (frames : List (Frame P)) :
    Stacks (vmLayout P)
  | .input => input
  | .output => output
  | .env => encodeValues env
  | .values => encodeValues values
  | .restore => encodeValues restore
  | .copy => encodeValues copy
  | .depth => List.replicate depth ()
  | .frames => encodeFrames P frames

def vmBoundaryStacks {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List V)
    (frames : List (Frame P)) : Stacks (vmLayout P) :=
  vmStacks P input output env values [] [] 0 frames

@[simp] theorem vmStacks_total {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool)
    (env values restore copy : List V) (depth : Nat) (frames : List (Frame P)) :
    total (vmLayout P)
        (vmStacks P input output env values restore copy depth frames) =
      input.length + output.length + encodedValuesSize env +
        encodedValuesSize values + encodedValuesSize restore +
        encodedValuesSize copy + depth + encodedFramesSize P frames := by
  classical
  have huniv : (@Finset.univ VMKey (vmLayout P).fintypeK : Finset VMKey) =
      {.input, .output, .env, .values, .restore, .copy, .depth, .frames} := by
    ext key
    cases key <;> simp
  simp [total, huniv, vmLayout, vmStacks]
  omega

@[simp] theorem vmBoundaryStacks_total {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values : List V)
    (frames : List (Frame P)) :
    total (vmLayout P) (vmBoundaryStacks P input output env values frames) =
      input.length + output.length + encodedValuesSize env +
        encodedValuesSize values + encodedFramesSize P frames := by
  simp [vmBoundaryStacks, encodedValuesSize]

end RegisterAutomata.PSpace.Lang.Runtime
