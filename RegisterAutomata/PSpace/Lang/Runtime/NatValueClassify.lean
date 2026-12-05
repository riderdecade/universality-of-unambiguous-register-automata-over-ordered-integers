import RegisterAutomata.PSpace.Lang.Runtime.VMEncoding

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

inductive NatClass
  | zero | one | many
  deriving Fintype, DecidableEq, Repr, Inhabited

def natClassOf (n : Nat) : NatClass :=
  if n = 0 then .zero else if n = 1 then .one else .many

inductive NatValueClassifyLabel
  | outer | firstWidth | width | payload | close | restore | fail
  deriving Fintype, DecidableEq

structure NatValueClassifyVar where
  tok : Option VTok
  present : Bool
  manyWidth : Bool
  result : NatClass
  deriving Fintype, DecidableEq, Inhabited

def classifyInit : NatValueClassifyVar :=
  { tok := none, present := false, manyWidth := false, result := .many }

def NatValueClassifyVar.isNatOpen (v : NatValueClassifyVar) : Bool :=
  decide (v.tok = some .natOpen)

def NatValueClassifyVar.isTrue (v : NatValueClassifyVar) : Bool :=
  decide (v.tok = some (.bit true))

def NatValueClassifyVar.isFalse (v : NatValueClassifyVar) : Bool :=
  decide (v.tok = some (.bit false))

def NatValueClassifyVar.isBit (v : NatValueClassifyVar) : Bool :=
  match v.tok with | some (.bit _) => true | _ => false

def NatValueClassifyVar.isClose (v : NatValueClassifyVar) : Bool :=
  decide (v.tok = some .close)

def NatValueClassifyVar.payloadResult (v : NatValueClassifyVar) : NatClass :=
  if v.manyWidth then .many else
    match v.tok with
    | some (.bit false) => .zero
    | some (.bit true) => .one
    | _ => .many

def NatValueClassifyVar.validLast (v : NatValueClassifyVar) : Bool :=
  !v.manyWidth || v.isTrue

/-- A finite parser for the canonical token encoding of a natural value.
It copies every consumed token to `copy`, validates the width/payload shape,
then restores the original value stack before halting with a finite class. -/
def natValueClassifyProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := NatValueClassifyLabel
  Var := NatValueClassifyVar
  main := .outer
  initial := classifyInit
  code
    | .outer =>
        .peek .values (fun _ tok => { classifyInit with tok := tok, present := tok.isSome })
          (.branch (fun v => v.present && v.isNatOpen)
            (.pop .values (fun v _ => v)
              (.push .copy (fun _ => .natOpen)
                (.load (fun _ => classifyInit) (.goto fun _ => .firstWidth))))
            (.goto fun _ => .fail))
    | .firstWidth =>
        .peek .values (fun _ tok => { classifyInit with tok := tok, present := tok.isSome })
          (.branch (fun v => v.present && v.isTrue)
            (.pop .values (fun v _ => v)
              (.push .copy (fun _ => .bit true)
                (.push .depth (fun _ => ())
                  (.load (fun _ => classifyInit) (.goto fun _ => .width)))))
            (.goto fun _ => .fail))
    | .width =>
        .peek .values (fun v tok => { v with tok := tok, present := tok.isSome })
          (.branch (fun v => v.present && v.isTrue)
            (.pop .values (fun v _ => v)
              (.push .copy (fun _ => .bit true)
                (.push .depth (fun _ => ())
                  (.load (fun _ => { classifyInit with manyWidth := true })
                    (.goto fun _ => .width)))))
            (.branch (fun v => v.present && v.isFalse)
              (.pop .values (fun v _ => v)
                (.push .copy (fun _ => .bit false)
                  (.load (fun v => { classifyInit with manyWidth := v.manyWidth })
                    (.goto fun _ => .payload))))
              (.goto fun _ => .fail)))
    | .payload =>
        .peek .values (fun v tok => { v with tok := tok, present := tok.isSome })
          (.branch (fun v => v.present && v.isBit)
            (.pop .values (fun v _ => { v with result := v.payloadResult })
              (.push .copy (fun v => v.tok.getD .close)
                (.pop .depth (fun v _ => v)
                  (.peek .depth (fun v top => { v with present := top.isSome })
                    (.branch (fun v => v.present)
                      (.load (fun v => { v with tok := none, present := false })
                        (.goto fun _ => .payload))
                      (.branch NatValueClassifyVar.validLast
                        (.load (fun v => { v with tok := none, present := false })
                          (.goto fun _ => .close))
                        (.goto fun _ => .fail)))))))
            (.goto fun _ => .fail))
    | .close =>
        .peek .values (fun v tok => { v with tok := tok, present := tok.isSome })
          (.branch (fun v => v.present && v.isClose)
            (.pop .values (fun v _ => v)
              (.push .copy (fun _ => .close)
                (.load (fun v => { v with tok := none, present := false })
                  (.goto fun _ => .restore))))
            (.goto fun _ => .fail))
    | .restore =>
        .peek .copy (fun v tok => { v with tok := tok, present := tok.isSome })
          (.branch (fun v => v.present)
            (.pop .copy (fun v _ => v)
              (.push .values (fun v => v.tok.getD .close)
                (.load (fun v => { v with tok := none, present := false })
                  (.goto fun _ => .restore))))
            .halt)
    | .fail => .goto fun _ => .fail

def natValueClassifyTime (n : Nat) : Nat := 2 * (encodeV (.nat n)).length + 1

def classifyStacks {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env values copy : List VTok)
    (depth : List Unit) (frames : List (FrameTok P)) : Stacks (vmLayout P)
  | .input => input
  | .output => output
  | .env => env
  | .values => values
  | .restore => []
  | .copy => copy
  | .depth => depth
  | .frames => frames

abbrev ClassifyCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) := (compile (natValueClassifyProg P)).Cfg

def classifyCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (label : Option NatValueClassifyLabel)
    (var : NatValueClassifyVar) (input output : List Bool)
    (env values copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) : ClassifyCfg P where
  l := label
  var := var
  stk := classifyStacks P input output env values copy depth frames

def natValueClassifySuccessCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (result : NatClass) (stk : Stacks (vmLayout P)) :
    ClassifyCfg P where
  l := none
  var := { classifyInit with manyWidth := decide (result = .many), result := result }
  stk := stk

def classifyRunFrom {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (cfg : ClassifyCfg P) (time : Nat) : Option (ClassifyCfg P) :=
  (fun current => current.bind (compile (natValueClassifyProg P)).step)^[time]
    (some cfg)

end RegisterAutomata.PSpace.Lang.Runtime
