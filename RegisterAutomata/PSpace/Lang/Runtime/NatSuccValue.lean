import RegisterAutomata.PSpace.Lang.Runtime.NatValueClassifyCorrect

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

inductive NatSuccValueLabel
  | outer | firstWidth | width | payload | close
  | emitPayload | delimiter | emitWidth | fail
  deriving Fintype, DecidableEq

structure NatSuccValueVar where
  tok : Option VTok
  present : Bool
  manyWidth : Bool
  carry : Bool
  deriving Fintype, DecidableEq, Inhabited

def natSuccInit : NatSuccValueVar :=
  { tok := none, present := false, manyWidth := false, carry := true }

def NatSuccValueVar.isNatOpen (v : NatSuccValueVar) : Bool :=
  decide (v.tok = some .natOpen)

def NatSuccValueVar.isTrue (v : NatSuccValueVar) : Bool :=
  decide (v.tok = some (.bit true))

def NatSuccValueVar.isFalse (v : NatSuccValueVar) : Bool :=
  decide (v.tok = some (.bit false))

def NatSuccValueVar.isBit (v : NatSuccValueVar) : Bool :=
  match v.tok with | some (.bit _) => true | _ => false

def NatSuccValueVar.isClose (v : NatSuccValueVar) : Bool :=
  decide (v.tok = some .close)

def NatSuccValueVar.inputBit (v : NatSuccValueVar) : Bool :=
  match v.tok with | some (.bit bit) => bit | _ => false

def NatSuccValueVar.outputTok (v : NatSuccValueVar) : VTok :=
  .bit (if v.carry then !v.inputBit else v.inputBit)

def NatSuccValueVar.nextCarry (v : NatSuccValueVar) : Bool :=
  v.carry && v.inputBit

def NatSuccValueVar.validLast (v : NatSuccValueVar) : Bool :=
  !v.manyWidth || v.isTrue

/-- A finite token transducer for successor on a canonical encoded natural.
It validates the width/payload structure, performs the carry least-significant
bit first, and rebuilds the canonical width prefix. -/
def natSuccValueProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := NatSuccValueLabel
  Var := NatSuccValueVar
  main := .outer
  initial := natSuccInit
  code
    | .outer =>
        .peek .values (fun _ tok => { natSuccInit with tok := tok, present := tok.isSome })
          (.branch (fun v => v.present && v.isNatOpen)
            (.pop .values (fun v _ => v)
              (.load (fun _ => natSuccInit) (.goto fun _ => .firstWidth)))
            (.goto fun _ => .fail))
    | .firstWidth =>
        .peek .values (fun _ tok => { natSuccInit with tok := tok, present := tok.isSome })
          (.branch (fun v => v.present && v.isTrue)
            (.pop .values (fun v _ => v)
              (.push .restore (fun _ => .bit true)
                (.push .depth (fun _ => ())
                  (.load (fun _ => natSuccInit) (.goto fun _ => .width)))))
            (.goto fun _ => .fail))
    | .width =>
        .peek .values (fun v tok => { v with tok := tok, present := tok.isSome })
          (.branch (fun v => v.present && v.isTrue)
            (.pop .values (fun v _ => v)
              (.push .restore (fun _ => .bit true)
                (.push .depth (fun _ => ())
                  (.load (fun _ => { natSuccInit with manyWidth := true })
                    (.goto fun _ => .width)))))
            (.branch (fun v => v.present && v.isFalse)
              (.pop .values (fun v _ => v)
                (.load (fun v => { natSuccInit with manyWidth := v.manyWidth })
                  (.goto fun _ => .payload)))
              (.goto fun _ => .fail)))
    | .payload =>
        .peek .values (fun v tok => { v with tok := tok, present := tok.isSome })
          (.branch (fun v => v.present && v.isBit)
            (.pop .values (fun v _ => v)
              (.push .copy (fun v => v.outputTok)
                (.pop .depth (fun v _ => { v with carry := v.nextCarry })
                  (.peek .depth (fun v top => { v with present := top.isSome })
                    (.branch (fun v => v.present)
                      (.load (fun v => { v with tok := none, present := false })
                        (.goto fun _ => .payload))
                      (.branch NatSuccValueVar.validLast
                        (.load (fun v => { v with present := false })
                          (.goto fun _ => .close))
                        (.goto fun _ => .fail)))))))
            (.goto fun _ => .fail))
    | .close =>
        .peek .values (fun v tok => { v with tok := tok, present := tok.isSome })
          (.branch (fun v => v.present && v.isClose)
            (.pop .values (fun v _ => v)
              (.branch (fun v => v.carry)
                (.push .copy (fun _ => .bit true)
                  (.push .restore (fun _ => .bit true)
                    (.push .values (fun _ => .close)
                      (.load (fun _ => natSuccInit) (.goto fun _ => .emitPayload)))))
                (.push .values (fun _ => .close)
                  (.load (fun _ => natSuccInit) (.goto fun _ => .emitPayload)))))
            (.goto fun _ => .fail))
    | .emitPayload =>
        .peek .copy (fun v tok => { v with tok := tok, present := tok.isSome })
          (.branch (fun v => v.present)
            (.pop .copy (fun v _ => v)
              (.push .values (fun v => v.tok.getD .close)
                (.load (fun _ => natSuccInit) (.goto fun _ => .emitPayload))))
            (.load (fun _ => natSuccInit) (.goto fun _ => .delimiter)))
    | .delimiter =>
        .push .values (fun _ => .bit false) (.goto fun _ => .emitWidth)
    | .emitWidth =>
        .peek .restore (fun v tok => { v with tok := tok, present := tok.isSome })
          (.branch (fun v => v.present)
            (.pop .restore (fun v _ => v)
              (.push .values (fun _ => .bit true)
                (.load (fun _ => natSuccInit) (.goto fun _ => .emitWidth))))
            (.load (fun _ => natSuccInit)
              (.push .values (fun _ => .natOpen) .halt)))
    | .fail => .goto fun _ => .fail

def natSuccValueTime (n : Nat) : Nat :=
  (encodeV (.nat n)).length + (encodeV (.nat (n + 1))).length

def natSuccStacks {F : Type} [Fintype F] [DecidableEq F]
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

abbrev NatSuccCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) := (compile (natSuccValueProg P)).Cfg

def natSuccCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (label : Option NatSuccValueLabel) (var : NatSuccValueVar)
    (input output : List Bool) (env values restore copy : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) : NatSuccCfg P where
  l := label
  var := var
  stk := natSuccStacks P input output env values restore copy depth frames

def natSuccRunFrom {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (cfg : NatSuccCfg P) (time : Nat) : Option (NatSuccCfg P) :=
  (fun current => current.bind (compile (natSuccValueProg P)).step)^[time]
    (some cfg)

end RegisterAutomata.PSpace.Lang.Runtime
