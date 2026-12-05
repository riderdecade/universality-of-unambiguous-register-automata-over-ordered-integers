import RegisterAutomata.PSpace.Lang.Runtime.ClearEnv
import RegisterAutomata.PSpace.Lang.Runtime.NatValueClassifyCorrect
import RegisterAutomata.PSpace.Machine.Seq

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

inductive OpenFoldScratch
  | restore | copy
  deriving Fintype, DecidableEq

inductive OpenFoldTok
  | none | foldTag | frameEnd | payload (tok : VTok) | other
  deriving Fintype, DecidableEq, Inhabited

structure OpenFoldVar where
  tok : OpenFoldTok
  present : Bool
  deriving Fintype, DecidableEq, Inhabited

def openFoldInit : OpenFoldVar := ⟨.none, false⟩

def classifyOpenFoldTok {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} : Option (FrameTok P) → OpenFoldTok
  | none => .none
  | some (.inl .foldTag) => .foldTag
  | some (.inl .frameEnd) => .frameEnd
  | some (.inr (.inr tok)) => .payload tok
  | some _ => .other

def OpenFoldVar.isFoldTag : OpenFoldVar → Bool
  | ⟨.foldTag, _⟩ => true
  | _ => false

def OpenFoldVar.isFrameEnd : OpenFoldVar → Bool
  | ⟨.frameEnd, _⟩ => true
  | _ => false

def OpenFoldVar.isPayload : OpenFoldVar → Bool
  | ⟨.payload _, _⟩ => true
  | _ => false

def OpenFoldVar.payload : OpenFoldVar → VTok
  | ⟨.payload tok, _⟩ => tok
  | _ => .close

def OpenFoldVar.isOpen (v : OpenFoldVar) : Bool :=
  match v.payload with
  | .natOpen | .listOpen => true
  | _ => false

def OpenFoldVar.isListOpen (v : OpenFoldVar) : Bool :=
  decide (v.tok = .payload .listOpen)

def OpenFoldVar.isClose (v : OpenFoldVar) : Bool :=
  decide (v.tok = .payload .close)

def payloadFrameTok {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (tok : VTok) : FrameTok P := .inr (.inr tok)

def openFoldFail {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} {Label : Type} (fail : Label) :
    TM2.Stmt (vmLayout P).Γ Label OpenFoldVar :=
  .load (fun _ => openFoldInit) (.goto fun _ => fail)

inductive OpenFoldHeaderLabel
  | tag | outer | fail
  deriving Fintype, DecidableEq

/-- Consume the static fold tag and the outer tuple opener. -/
def openFoldHeaderProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := OpenFoldHeaderLabel
  Var := OpenFoldVar
  main := .tag
  initial := openFoldInit
  code
    | .tag =>
        .peek .frames (fun _ tok => ⟨classifyOpenFoldTok tok, tok.isSome⟩)
          (.branch OpenFoldVar.isFoldTag
            (.pop .frames (fun var _ => var)
              (.load (fun _ => openFoldInit) (.goto fun _ => .outer)))
            (openFoldFail .fail))
    | .outer =>
        .peek .frames (fun _ tok => ⟨classifyOpenFoldTok tok, tok.isSome⟩)
          (.branch OpenFoldVar.isListOpen
            (.pop .frames (fun var _ => var)
              (.load (fun _ => openFoldInit) .halt))
            (openFoldFail .fail))
    | .fail => .goto fun _ => .fail

inductive FrameValueReadLabel
  | scan | emit | fail
  deriving Fintype, DecidableEq

def pushScratch {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (side : OpenFoldScratch) (value : OpenFoldVar → VTok)
    (next : TM2.Stmt (vmLayout P).Γ FrameValueReadLabel OpenFoldVar) :
    TM2.Stmt (vmLayout P).Γ FrameValueReadLabel OpenFoldVar :=
  match side with
  | .restore => .push .restore value next
  | .copy => .push .copy value next

def peekScratch {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (side : OpenFoldScratch)
    (update : OpenFoldVar → Option VTok → OpenFoldVar)
    (next : TM2.Stmt (vmLayout P).Γ FrameValueReadLabel OpenFoldVar) :
    TM2.Stmt (vmLayout P).Γ FrameValueReadLabel OpenFoldVar :=
  match side with
  | .restore => .peek .restore update next
  | .copy => .peek .copy update next

def popScratch {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (side : OpenFoldScratch)
    (update : OpenFoldVar → Option VTok → OpenFoldVar)
    (next : TM2.Stmt (vmLayout P).Γ FrameValueReadLabel OpenFoldVar) :
    TM2.Stmt (vmLayout P).Γ FrameValueReadLabel OpenFoldVar :=
  match side with
  | .restore => .pop .restore update next
  | .copy => .pop .copy update next

/-- Read one balanced self-delimiting value from the frame tape, using the
selected scratch tape as a reverse buffer, and replay it onto `values`. -/
def frameValueToValuesProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (side : OpenFoldScratch) : Prog (vmLayout P) where
  Label := FrameValueReadLabel
  Var := OpenFoldVar
  main := .scan
  initial := openFoldInit
  code
    | .scan => by
        let again : TM2.Stmt (vmLayout P).Γ FrameValueReadLabel OpenFoldVar :=
          .load (fun _ => openFoldInit) (.goto fun _ => .scan)
        let finish : TM2.Stmt (vmLayout P).Γ FrameValueReadLabel OpenFoldVar :=
          .load (fun _ => openFoldInit) (.goto fun _ => .emit)
        let close : TM2.Stmt (vmLayout P).Γ FrameValueReadLabel OpenFoldVar :=
          .pop .depth (fun var _ => var)
            (.peek .depth (fun var top => ⟨var.tok, top.isSome⟩)
              (.branch (fun var => var.present) again finish))
        let after : TM2.Stmt (vmLayout P).Γ FrameValueReadLabel OpenFoldVar :=
          .branch OpenFoldVar.isOpen
            (.push .depth (fun _ => ()) again)
            (.branch OpenFoldVar.isClose close again)
        exact .peek .frames (fun _ tok => ⟨classifyOpenFoldTok tok, tok.isSome⟩)
          (.branch OpenFoldVar.isPayload
            (.pop .frames (fun var _ => var)
              (pushScratch side OpenFoldVar.payload after))
            (openFoldFail .fail))
    | .emit =>
        peekScratch side (fun _ tok =>
          ⟨match tok with | some value => .payload value | none => .none,
            tok.isSome⟩)
          (.branch (fun var => var.present)
            (popScratch side (fun var _ => var)
              (.push .values OpenFoldVar.payload
                (.load (fun _ => openFoldInit) (.goto fun _ => .emit))))
            (.load (fun _ => openFoldInit) .halt))
    | .fail => .goto fun _ => .fail

inductive MoveValueScratchLabel
  | scan | fail
  deriving Fintype, DecidableEq

def pushMoveScratch {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (side : OpenFoldScratch) (value : OpenFoldVar → VTok)
    (next : TM2.Stmt (vmLayout P).Γ MoveValueScratchLabel OpenFoldVar) :
    TM2.Stmt (vmLayout P).Γ MoveValueScratchLabel OpenFoldVar :=
  match side with
  | .restore => .push .restore value next
  | .copy => .push .copy value next

/-- Move the top balanced value from `values` to a reverse scratch tape. -/
def moveValueToScratchProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (side : OpenFoldScratch) : Prog (vmLayout P) where
  Label := MoveValueScratchLabel
  Var := OpenFoldVar
  main := .scan
  initial := openFoldInit
  code
    | .scan => by
        let again : TM2.Stmt (vmLayout P).Γ MoveValueScratchLabel OpenFoldVar :=
          .load (fun _ => openFoldInit) (.goto fun _ => .scan)
        let close : TM2.Stmt (vmLayout P).Γ MoveValueScratchLabel OpenFoldVar :=
          .pop .depth (fun var _ => var)
            (.peek .depth (fun var top => ⟨var.tok, top.isSome⟩)
              (.branch (fun var => var.present) again
                (.load (fun _ => openFoldInit) .halt)))
        let after : TM2.Stmt (vmLayout P).Γ MoveValueScratchLabel OpenFoldVar :=
          .branch OpenFoldVar.isOpen
            (.push .depth (fun _ => ()) again)
            (.branch OpenFoldVar.isClose close again)
        exact .peek .values (fun _ tok =>
          ⟨match tok with | some value => .payload value | none => .none,
            tok.isSome⟩)
          (.branch OpenFoldVar.isPayload
            (.pop .values (fun var _ => var)
              (pushMoveScratch side OpenFoldVar.payload after))
            (openFoldFail .fail))
    | .fail => .goto fun _ => .fail

inductive SavedToRestoreLabel
  | open | scan | fail
  deriving Fintype, DecidableEq

/-- Consume the saved-environment list and leave its reversed encoding above
the already saved index on `restore`. -/
def savedToRestoreProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := SavedToRestoreLabel
  Var := OpenFoldVar
  main := .open
  initial := openFoldInit
  code
    | .open =>
        .peek .frames (fun _ tok => ⟨classifyOpenFoldTok tok, tok.isSome⟩)
          (.branch OpenFoldVar.isListOpen
            (.pop .frames (fun var _ => var)
              (.push .restore (fun _ => .listOpen)
                (.push .depth (fun _ => ())
                  (.load (fun _ => openFoldInit) (.goto fun _ => .scan)))))
            (openFoldFail .fail))
    | .scan => by
        let again : TM2.Stmt (vmLayout P).Γ SavedToRestoreLabel OpenFoldVar :=
          .load (fun _ => openFoldInit) (.goto fun _ => .scan)
        let close : TM2.Stmt (vmLayout P).Γ SavedToRestoreLabel OpenFoldVar :=
          .pop .depth (fun var _ => var)
            (.peek .depth (fun var top => ⟨var.tok, top.isSome⟩)
              (.branch (fun var => var.present) again
                (.load (fun _ => openFoldInit) .halt)))
        let after : TM2.Stmt (vmLayout P).Γ SavedToRestoreLabel OpenFoldVar :=
          .branch OpenFoldVar.isOpen
            (.push .depth (fun _ => ()) again)
            (.branch OpenFoldVar.isClose close again)
        exact .peek .frames (fun _ tok => ⟨classifyOpenFoldTok tok, tok.isSome⟩)
          (.branch OpenFoldVar.isPayload
            (.pop .frames (fun var _ => var)
              (.push .restore OpenFoldVar.payload after))
            (openFoldFail .fail))
    | .fail => .goto fun _ => .fail

inductive OpenFoldFooterLabel
  | close | frameEnd | fail
  deriving Fintype, DecidableEq

def openFoldFooterProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := OpenFoldFooterLabel
  Var := OpenFoldVar
  main := .close
  initial := openFoldInit
  code
    | .close =>
        .peek .frames (fun _ tok => ⟨classifyOpenFoldTok tok, tok.isSome⟩)
          (.branch OpenFoldVar.isClose
            (.pop .frames (fun var _ => var)
              (.load (fun _ => openFoldInit) (.goto fun _ => .frameEnd)))
            (openFoldFail .fail))
    | .frameEnd =>
        .peek .frames (fun _ tok => ⟨classifyOpenFoldTok tok, tok.isSome⟩)
          (.branch OpenFoldVar.isFrameEnd
            (.pop .frames (fun var _ => var)
              (.load (fun _ => openFoldInit) .halt))
            (openFoldFail .fail))
    | .fail => .goto fun _ => .fail

inductive EmitScratchLabel
  | emit
  deriving Fintype, DecidableEq

def peekEmitScratch {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (side : OpenFoldScratch)
    (update : OpenFoldVar → Option VTok → OpenFoldVar)
    (next : TM2.Stmt (vmLayout P).Γ EmitScratchLabel OpenFoldVar) :
    TM2.Stmt (vmLayout P).Γ EmitScratchLabel OpenFoldVar :=
  match side with
  | .restore => .peek .restore update next
  | .copy => .peek .copy update next

def popEmitScratch {F : Type} [Fintype F] [DecidableEq F]
    {P : Program F} (side : OpenFoldScratch)
    (update : OpenFoldVar → Option VTok → OpenFoldVar)
    (next : TM2.Stmt (vmLayout P).Γ EmitScratchLabel OpenFoldVar) :
    TM2.Stmt (vmLayout P).Γ EmitScratchLabel OpenFoldVar :=
  match side with
  | .restore => .pop .restore update next
  | .copy => .pop .copy update next

def emitScratchProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (side : OpenFoldScratch) : Prog (vmLayout P) where
  Label := EmitScratchLabel
  Var := OpenFoldVar
  main := .emit
  initial := openFoldInit
  code
    | .emit =>
        peekEmitScratch side (fun _ tok =>
          ⟨match tok with | some value => .payload value | none => .none,
            tok.isSome⟩)
          (.branch (fun var => var.present)
            (popEmitScratch side (fun var _ => var)
              (.push .values OpenFoldVar.payload
                (.load (fun _ => openFoldInit) (.goto fun _ => .emit))))
            (.load (fun _ => openFoldInit) .halt))

/-- Reset the finite local variable on every successful halt. -/
def resetHaltStmt {L : Layout} {Label Var : Type} (initial : Var) :
    TM2.Stmt L.Γ Label Var → TM2.Stmt L.Γ Label Var
  | .push key value next => .push key value (resetHaltStmt initial next)
  | .peek key update next => .peek key update (resetHaltStmt initial next)
  | .pop key update next => .pop key update (resetHaltStmt initial next)
  | .load update next => .load update (resetHaltStmt initial next)
  | .branch test yes no =>
      .branch test (resetHaltStmt initial yes) (resetHaltStmt initial no)
  | .goto next => .goto next
  | .halt => .load (fun _ => initial) .halt

def resetHaltProg {L : Layout} (Q : Prog L) : Prog L where
  Label := Q.Label
  Var := Q.Var
  main := Q.main
  initial := Q.initial
  code label := resetHaltStmt Q.initial (Q.code label)

def natValidateProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  resetHaltProg (natValueClassifyProg P)

def openFoldFrameProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  Prog.seq (clearEnvProg P)
    (Prog.seq (openFoldHeaderProg P)
      (Prog.seq (frameValueToValuesProg P .restore)
        (Prog.seq (natValidateProg P)
          (Prog.seq (moveValueToScratchProg P .restore)
            (Prog.seq (frameValueToValuesProg P .copy)
              (Prog.seq (natValidateProg P)
                (Prog.seq (moveValueToScratchProg P .copy)
                  (Prog.seq (savedToRestoreProg P)
                    (Prog.seq (openFoldFooterProg P)
                      (Prog.seq (emitScratchProg P .restore)
                        (emitScratchProg P .copy)))))))))))

def openFoldFrameTime (current : List V) (index remaining : Nat)
    (saved : List V) : Nat :=
  (encodeValues current).length + 1 + 2 +
    (2 * (encodeV (.nat index)).length + 1) +
    natValueClassifyTime index + (encodeV (.nat index)).length +
    (2 * (encodeV (.nat remaining)).length + 1) +
    natValueClassifyTime remaining + (encodeV (.nat remaining)).length +
    (encodeV (.list saved)).length + 2 +
    ((encodeV (.list saved)).length + (encodeV (.nat index)).length + 1) +
    ((encodeV (.nat remaining)).length + 1)

end RegisterAutomata.PSpace.Lang.Runtime
