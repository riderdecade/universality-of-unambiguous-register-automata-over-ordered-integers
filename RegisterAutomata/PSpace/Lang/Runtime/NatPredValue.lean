import RegisterAutomata.PSpace.Lang.Runtime.NatValueClassifyCorrect

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

inductive NatPredValueLabel
  | outer | firstWidth | width | payload | close
  | shrinkPayload | shrinkWidth
  | emitPayload | delimiter | emitWidth | fail
  deriving Fintype, DecidableEq

structure NatPredValueVar where
  tok : Option VTok
  present : Bool
  manyWidth : Bool
  borrow : Bool
  lastOut : Bool
  deriving Fintype, DecidableEq, Inhabited

def natPredInit : NatPredValueVar :=
  { tok := none, present := false, manyWidth := false,
    borrow := true, lastOut := false }

def NatPredValueVar.isNatOpen (v : NatPredValueVar) : Bool :=
  decide (v.tok = some .natOpen)

def NatPredValueVar.isTrue (v : NatPredValueVar) : Bool :=
  decide (v.tok = some (.bit true))

def NatPredValueVar.isFalse (v : NatPredValueVar) : Bool :=
  decide (v.tok = some (.bit false))

def NatPredValueVar.isBit (v : NatPredValueVar) : Bool :=
  match v.tok with | some (.bit _) => true | _ => false

def NatPredValueVar.isClose (v : NatPredValueVar) : Bool :=
  decide (v.tok = some .close)

def NatPredValueVar.inputBit (v : NatPredValueVar) : Bool :=
  match v.tok with | some (.bit bit) => bit | _ => false

def NatPredValueVar.outputBit (v : NatPredValueVar) : Bool :=
  if v.borrow then !v.inputBit else v.inputBit

def NatPredValueVar.outputTok (v : NatPredValueVar) : VTok :=
  .bit v.outputBit

def NatPredValueVar.nextBorrow (v : NatPredValueVar) : Bool :=
  v.borrow && !v.inputBit

def NatPredValueVar.validLast (v : NatPredValueVar) : Bool :=
  !v.manyWidth || v.isTrue

def NatPredValueVar.shouldShrink (v : NatPredValueVar) : Bool :=
  v.manyWidth && !v.lastOut

/-- A finite token transducer for predecessor on a positive canonical natural.
It validates the complete encoding, performs LSB-first borrow, and removes the
redundant high zero and width marker exactly at powers of two. -/
def natPredValueProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := NatPredValueLabel
  Var := NatPredValueVar
  main := .outer
  initial := natPredInit
  code
    | .outer =>
        .peek .values (fun _ tok => { natPredInit with tok := tok, present := tok.isSome })
          (.branch (fun v => v.present && v.isNatOpen)
            (.pop .values (fun v _ => v)
              (.load (fun _ => natPredInit) (.goto fun _ => .firstWidth)))
            (.goto fun _ => .fail))
    | .firstWidth =>
        .peek .values (fun _ tok => { natPredInit with tok := tok, present := tok.isSome })
          (.branch (fun v => v.present && v.isTrue)
            (.pop .values (fun v _ => v)
              (.push .restore (fun _ => .bit true)
                (.push .depth (fun _ => ())
                  (.load (fun _ => natPredInit) (.goto fun _ => .width)))))
            (.goto fun _ => .fail))
    | .width =>
        .peek .values (fun v tok => { v with tok := tok, present := tok.isSome })
          (.branch (fun v => v.present && v.isTrue)
            (.pop .values (fun v _ => v)
              (.push .restore (fun _ => .bit true)
                (.push .depth (fun _ => ())
                  (.load (fun _ => { natPredInit with manyWidth := true })
                    (.goto fun _ => .width)))))
            (.branch (fun v => v.present && v.isFalse)
              (.pop .values (fun v _ => v)
                (.load (fun v => { natPredInit with manyWidth := v.manyWidth })
                  (.goto fun _ => .payload)))
              (.goto fun _ => .fail)))
    | .payload =>
        .peek .values (fun v tok => { v with tok := tok, present := tok.isSome })
          (.branch (fun v => v.present && v.isBit)
            (.pop .values (fun v _ => v)
              (.push .copy (fun v => v.outputTok)
                (.pop .depth (fun v _ =>
                    { v with borrow := v.nextBorrow, lastOut := v.outputBit })
                  (.peek .depth (fun v top => { v with present := top.isSome })
                    (.branch (fun v => v.present)
                      (.load (fun v =>
                          { v with tok := none, present := false, lastOut := false })
                        (.goto fun _ => .payload))
                      (.branch NatPredValueVar.validLast
                        (.load (fun v => { v with present := false })
                          (.goto fun _ => .close))
                        (.goto fun _ => .fail)))))))
            (.goto fun _ => .fail))
    | .close =>
        .peek .values (fun v tok => { v with tok := tok, present := tok.isSome })
          (.branch (fun v => v.present && v.isClose)
            (.pop .values (fun v _ => v)
              (.branch (fun v => v.borrow)
                (.goto fun _ => .fail)
                (.branch NatPredValueVar.shouldShrink
                  (.goto fun _ => .shrinkPayload)
                  (.push .values (fun _ => .close)
                    (.load (fun _ => natPredInit) (.goto fun _ => .emitPayload)))))
            )
            (.goto fun _ => .fail))
    | .shrinkPayload =>
        .pop .copy (fun v _ => v) (.goto fun _ => .shrinkWidth)
    | .shrinkWidth =>
        .pop .restore (fun _ _ => natPredInit)
          (.push .values (fun _ => .close) (.goto fun _ => .emitPayload))
    | .emitPayload =>
        .peek .copy (fun v tok => { v with tok := tok, present := tok.isSome })
          (.branch (fun v => v.present)
            (.pop .copy (fun v _ => v)
              (.push .values (fun v => v.tok.getD .close)
                (.load (fun _ => natPredInit) (.goto fun _ => .emitPayload))))
            (.load (fun _ => natPredInit) (.goto fun _ => .delimiter)))
    | .delimiter =>
        .push .values (fun _ => .bit false) (.goto fun _ => .emitWidth)
    | .emitWidth =>
        .peek .restore (fun v tok => { v with tok := tok, present := tok.isSome })
          (.branch (fun v => v.present)
            (.pop .restore (fun v _ => v)
              (.push .values (fun _ => .bit true)
                (.load (fun _ => natPredInit) (.goto fun _ => .emitWidth))))
            (.load (fun _ => natPredInit)
              (.push .values (fun _ => .natOpen) .halt)))
    | .fail => .goto fun _ => .fail

def natPredValueTime (n : Nat) : Nat :=
  (encodeV (.nat (n + 1))).length + (encodeV (.nat n)).length +
    (if BinaryBudget.width (n + 1) = BinaryBudget.width n then 0 else 2)

def natPredStacks {F : Type} [Fintype F] [DecidableEq F]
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

abbrev NatPredCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) := (compile (natPredValueProg P)).Cfg

def natPredCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (label : Option NatPredValueLabel) (var : NatPredValueVar)
    (input output : List Bool) (env values restore copy : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) : NatPredCfg P where
  l := label
  var := var
  stk := natPredStacks P input output env values restore copy depth frames

def natPredRunFrom {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (cfg : NatPredCfg P) (time : Nat) : Option (NatPredCfg P) :=
  (fun current => current.bind (compile (natPredValueProg P)).step)^[time]
    (some cfg)

end RegisterAutomata.PSpace.Lang.Runtime
