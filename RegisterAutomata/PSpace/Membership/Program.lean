import RegisterAutomata.PSpace.Lang.SpaceLib
import RegisterAutomata.PSpace.Lang.Wrappers

/-!
Source program of the membership decider: a port of the binary codec
parser and of `CompactWire.modularDecisionChecked` to `AL`.

Values: numbers and Booleans are `V.nat`; tuples and lists are `V.list`;
signed values in `{0, 1, -1}` are coded as `0, 1, 2`.  Parsers return
`[value, rest]`.
-/

namespace RegisterAutomata.PSpace.Mem

open RegisterAutomata.PSpace
open RegisterAutomata.PSpace.Lang
open RegisterAutomata.PSpace.Lang.Lib

inductive MF
  | add | sub | mul | divmod | len
  | pow | fact | lg | append
  | width | num | pnat | pbool | pconst | pconsts | ptriple | pprog | prow
  | psrow | ptable | pbools | pmachine | pinput
  | rowB | stateB | tableB | radius | anchors
  | stateControl | stateDigit | stateTags | tagsZero
  | alphabetSize | controlSize | denseControl | denseDigit | denseValues
  | equalityCode | lessCode | canonicalCode | prefixCode | oldCode | newCode
  | payloadSlot | slotTag | instructionCode | translated | simulationCode
  | guardEntry | checkerGuard | step | run | exec
  | enabled | checkerEnabled | sourceConfigs | pairConfigs | pairTr | squareEntry
  | finalEntry | configFinal | pairInit | pairFin | signedProd | sqInit | sqFin
  | signedRes | initRes | finRes
  | power | msq | resI | resJ | residue | checkT
  | formBound | configBound | equivB | decision | main
  deriving DecidableEq, Fintype

abbrev E := Expr MF

/-! ### Expression shorthands -/

def N (n : ℕ) : E := .lit (.nat n)
def v (i : ℕ) : E := .var i
def nilE : E := .op .nil []
def consE (a l : E) : E := .op .cons [a, l]
def headE (a : E) : E := .op .head [a]
def tailE (a : E) : E := .op .tail [a]
def isNilE (a : E) : E := .op .isNil [a]
def isZ (a : E) : E := .op .isZero [a]
def succE (a : E) : E := .op .succ [a]
def predE (a : E) : E := .op .pred [a]
def iteE (c y n : E) : E := .ite c y n
def letE (a b : E) : E := .letE a b
def c1 (f : MF) (a : E) : E := .call f [a]
def c2 (f : MF) (a b : E) : E := .call f [a, b]
def c3 (f : MF) (a b c : E) : E := .call f [a, b, c]
def c4 (f : MF) (a b c d : E) : E := .call f [a, b, c, d]
def c5 (f : MF) (a b c d e : E) : E := .call f [a, b, c, d, e]
def addX (a b : E) : E := c2 .add a b
def subX (a b : E) : E := c2 .sub a b
def mulX (a b : E) : E := c2 .mul a b
def divX (a b : E) : E := SN.divX .divmod a b
def modX (a b : E) : E := SN.modX .divmod a b
def lenX (a : E) : E := c1 .len a
def powX (a b : E) : E := c2 .pow a b
def appX (a b : E) : E := c2 .append a b
def list1 (a : E) : E := consE a nilE
def list2 (a b : E) : E := consE a (list1 b)
def list3 (a b c : E) : E := consE a (list2 b c)
def list5 (a b c d e : E) : E := consE a (consE b (list3 c d e))
def f0 (e : E) : E := SB.fldE 0 e
def f1 (e : E) : E := SB.fldE 1 e
def f2 (e : E) : E := SB.fldE 2 e
def f3 (e : E) : E := SB.fldE 3 e
def f4 (e : E) : E := SB.fldE 4 e
def eqX (a b : E) : E := isZ (addX (subX a b) (subX b a))
def ltX (a b : E) : E := isZ (isZ (subX b a))
def leX (a b : E) : E := isZ (subX a b)
def andX (a b : E) : E := iteE a b (N 0)
def orX (a b : E) : E := iteE a (N 1) b
def nzX (a : E) : E := isZ (isZ a)
def nthX (xs i : E) : E := SB.nthE xs i
def getDX (xs i d : E) : E := SB.getDE xs i d
def headDX (xs : E) : E := iteE (isNilE xs) (N 0) (headE xs)

/-- Index handled by a `foldr` loop whose bound is `ne` (already shifted). -/
def revX (ne : E) : E := predE (subX ne (v 0))

/-! ### Guard program constructors -/

def instrE (o s t : E) : E := list3 o s t
def oneE (o s t : E) : E := list1 (instrE o s t)
def truthE : E := oneE (N 0) (N 0) (N 0)
def negC (g : E) : E := appX g (oneE (N 3) (N 0) (N 0))
def andC (g h : E) : E := appX (appX g h) (oneE (N 4) (N 0) (N 0))
def falseE : E := negC truthE

/-! ### Accessors of the compiled arguments `[[s, z, anchors], a, machine]` -/

def specS (w : E) : E := f0 (f0 w)
def specZ (w : E) : E := f1 (f0 w)
def specA (w : E) : E := f2 (f0 w)
def alphaA (w : E) : E := f1 w
def machE (w : E) : E := f2 w
def machQ (w : E) : E := f0 (f0 (machE w))
def machK (w : E) : E := f1 (f0 (machE w))
def machI (w : E) : E := f2 (f0 (machE w))
def machF (w : E) : E := f1 (machE w)
def machT (w : E) : E := f2 (machE w)

/-! ### Parsers -/

def widthBody : E :=
  iteE (isZ (headE (v 0))) (list2 (N 0) (tailE (v 0)))
    (letE (c1 .width (tailE (v 0))) (list2 (succE (f0 (v 0))) (f1 (v 0))))

/-- `[bits, w]`. -/
def numBody : E :=
  iteE (isZ (v 1)) (list2 (N 0) (v 0))
    (letE (c2 .num (tailE (v 0)) (predE (v 1)))
      (list2 (addX (headE (v 1)) (addX (f0 (v 0)) (f0 (v 0)))) (f1 (v 0))))

def pnatBody : E := letE (c1 .width (v 0)) (c2 .num (f1 (v 0)) (f0 (v 0)))

def pboolBody : E := list2 (headE (v 0)) (tailE (v 0))

def listBody (item self : MF) : E :=
  iteE (isZ (headE (v 0))) (list2 nilE (tailE (v 0)))
    (letE (c1 item (tailE (v 0)))
      (letE (c1 self (f1 (v 0)))
        (list2 (consE (f0 (v 1)) (f0 (v 0))) (f1 (v 0)))))

def pconstBody : E :=
  letE (c1 .pnat (tailE (v 0)))
    (list2 (list2 (headE (v 1)) (f0 (v 0))) (f1 (v 0)))

/-- Three fields in sequence. -/
def seq3Body (a b c : MF) : E :=
  letE (c1 a (v 0))
    (letE (c1 b (f1 (v 0)))
      (letE (c1 c (f1 (v 0)))
        (list2 (list3 (f0 (v 2)) (f0 (v 1)) (f0 (v 0))) (f1 (v 0)))))

def pinputBody : E :=
  letE (c1 .pconsts (v 0))
    (letE (c1 .pnat (f1 (v 0)))
      (letE (c1 .pmachine (f1 (v 0)))
        (list3 (f0 (v 2)) (f0 (v 1)) (f0 (v 0)))))

/-! ### Sizes of the table and the constants -/

/-- Sum over the elements `x` of `var 0` of `g x`, where `g` is a unary function. -/
def sumBody (g : MF) : E :=
  letE (lenX (v 0))
    (.fold (v 0) (N 0) (addX (c1 g (nthX (v 3) (revX (v 2)))) (v 1)))

/-- `[constant]` summand used for the radius: the magnitude. -/
def radiusBody : E :=
  letE (lenX (v 0))
    (.fold (v 0) (N 0) (addX (f1 (nthX (v 3) (revX (v 2)))) (v 1)))

/-- `[R, cs]`. -/
def anchorsBody : E :=
  letE (lenX (v 1))
    (.fold (v 0) nilE
      (consE
        (letE (nthX (v 4) (revX (v 2)))
          (iteE (f0 (v 0)) (subX (v 4) (f1 (v 0))) (addX (v 4) (f1 (v 0)))))
        (v 1)))

/-! ### Control numbering -/

/-- `[k, s, p]`. -/
def stateControlBody : E := divX (predE (v 2)) (powX (addX (v 1) (N 2)) (v 0))

/-- `[k, s, p, i]`. -/
def stateDigitBody : E :=
  modX (divX (modX (predE (v 2)) (powX (addX (v 1) (N 2)) (v 0)))
    (powX (addX (v 1) (N 2)) (v 3))) (addX (v 1) (N 2))

/-- `[k, s, p]`. -/
def stateTagsBody : E :=
  .fold (v 0) nilE
    (consE (c4 .stateDigit (v 2) (v 3) (v 4) (revX (v 2))) (v 1))

/-- `[k, s, p, z]`. -/
def tagsZeroBody : E :=
  .fold (v 0) (N 1)
    (iteE (eqX (c4 .stateDigit (v 2) (v 3) (v 4) (v 0)) (succE (v 5))) (v 1) (N 0))

def letterSymX (s x : E) : E := divX (predE x) (addX s (N 2))
def letterTagX (s x : E) : E := modX (predE x) (addX s (N 2))

/-- `[w]`. -/
def alphabetSizeBody : E := addX (mulX (alphaA (v 0)) (addX (specS (v 0)) (N 2))) (N 1)

/-- `[w]`. -/
def controlSizeBody : E :=
  addX (mulX (machQ (v 0)) (powX (addX (specS (v 0)) (N 2)) (machK (v 0)))) (N 1)

def regCountX (w : E) : E := succE (machK w)

/-- `[k, L, n]`. -/
def denseControlBody : E := divX (v 2) (powX (succE (v 1)) (v 0))

/-- `[k, L, n, i]`. -/
def denseDigitBody : E :=
  modX (divX (modX (v 2) (powX (succE (v 1)) (v 0))) (powX (succE (v 1)) (v 3)))
    (succE (v 1))

/-- `[k, L, n]`. -/
def denseValuesBody : E :=
  .fold (v 0) nilE
    (consE (c4 .denseDigit (v 2) (v 3) (v 4) (revX (v 2))) (v 1))

/-! ### Guard programs -/

/-- `[s, t1, t2, a, b]`. -/
def equalityCodeBody : E :=
  iteE (eqX (v 1) (v 2))
    (iteE (orX (isZ (v 1)) (eqX (v 1) (succE (v 0)))) (oneE (N 1) (v 3) (v 4)) truthE)
    falseE

/-- `[s, t1, t2, a, b]`. -/
def lessCodeBody : E :=
  iteE (eqX (v 1) (v 2))
    (iteE (orX (isZ (v 1)) (eqX (v 1) (succE (v 0)))) (oneE (N 2) (v 3) (v 4)) falseE)
    (iteE (ltX (v 1) (v 2)) truthE falseE)

/-- `[s, t, slot]`. -/
def canonicalCodeBody : E :=
  iteE (isZ (v 1)) (oneE (N 2) (v 2) (N 1))
    (iteE (eqX (v 1) (succE (v 0))) (oneE (N 2) (N 1) (v 2)) (oneE (N 1) (v 2) (N 1)))

/-- `[k]`. -/
def prefixCodeBody : E :=
  .fold (succE (v 0)) truthE
    (andC (oneE (N 1) (addX (addX (v 2) (N 2)) (subX (v 2) (v 0))) (N 0)) (v 1))

def envK (p : E) : E := f0 (f0 p)
def envS (p : E) : E := f1 (f0 p)
def envT (p : E) : E := f1 p
def envO (p : E) : E := f2 p
def envN (p : E) : E := f3 p
def envA (p : E) : E := f4 p

/-- `[p]`. -/
def oldCodeBody : E :=
  letE (envK (v 0))
    (.fold (v 0) truthE
      (andC
        (c3 .canonicalCode (envS (v 3)) (getDX (envO (v 3)) (revX (v 2)) (N 0))
          (addX (N 2) (revX (v 2))))
        (v 1)))

/-- `[p]`. -/
def newCodeBody : E :=
  letE (envK (v 0))
    (.fold (v 0) truthE
      (andC
        (c3 .canonicalCode (envS (v 3)) (getDX (envN (v 3)) (revX (v 2)) (N 0))
          (addX (addX (v 2) (N 3)) (revX (v 2))))
        (v 1)))

/-- `[k, i]`. -/
def payloadSlotBody : E :=
  iteE (isZ (v 1)) (N 0)
    (iteE (leX (v 1) (v 0)) (succE (v 1))
      (iteE (leX (v 1) (addX (v 0) (v 0))) (succE (succE (v 1))) (N 1)))

/-- `[p, i]`. -/
def slotTagBody : E :=
  iteE (isZ (v 1)) (envT (v 0))
    (iteE (leX (v 1) (envK (v 0))) (getDX (envO (v 0)) (predE (v 1)) (N 0))
      (iteE (leX (v 1) (addX (envK (v 0)) (envK (v 0))))
        (getDX (envN (v 0)) (subX (v 1) (succE (envK (v 0)))) (N 0))
        (succE (getDX (envA (v 0))
          (subX (v 1) (succE (addX (envK (v 0)) (envK (v 0))))) (N 0)))))

/-- `[p, op]`. -/
def instructionCodeBody : E :=
  iteE (eqX (f0 (v 1)) (N 1))
    (c5 .equalityCode (envS (v 0)) (c2 .slotTag (v 0) (f1 (v 1)))
      (c2 .slotTag (v 0) (f2 (v 1))) (c2 .payloadSlot (envK (v 0)) (f1 (v 1)))
      (c2 .payloadSlot (envK (v 0)) (f2 (v 1))))
    (iteE (eqX (f0 (v 1)) (N 2))
      (c5 .lessCode (envS (v 0)) (c2 .slotTag (v 0) (f1 (v 1)))
        (c2 .slotTag (v 0) (f2 (v 1))) (c2 .payloadSlot (envK (v 0)) (f1 (v 1)))
        (c2 .payloadSlot (envK (v 0)) (f2 (v 1))))
      (list1 (v 1)))

/-- `[p, g]`. -/
def translatedBody : E :=
  letE (lenX (v 1))
    (.fold (v 0) nilE
      (appX (c2 .instructionCode (v 3) (nthX (v 4) (revX (v 2)))) (v 1)))

/-- `[p, g]`. -/
def simulationCodeBody : E :=
  andC (oneE (N 1) (addX (envK (v 0)) (N 2)) (N 1))
    (andC (c3 .canonicalCode (envS (v 0)) (envT (v 0)) (N 0))
      (andC (c1 .oldCode (v 0))
        (andC (c1 .newCode (v 0)) (c2 .translated (v 0) (v 1)))))

def getGuardX (t a b c : E) : E := getDX (getDX (getDX t a nilE) b nilE) c nilE

/-- `[w, src, x, tgt]`. -/
def guardEntryBody : E :=
  iteE (isZ (v 1))
    (iteE (andX (isZ (v 2)) (andX (nzX (v 3))
        (andX (eqX (c3 .stateControl (machK (v 0)) (specS (v 0)) (v 3)) (machI (v 0)))
          (c4 .tagsZero (machK (v 0)) (specS (v 0)) (v 3) (specZ (v 0))))))
      (c1 .prefixCode (machK (v 0))) falseE)
    (iteE (andX (nzX (v 2)) (nzX (v 3)))
      (c2 .simulationCode
        (list5 (list2 (machK (v 0)) (specS (v 0))) (letterTagX (specS (v 0)) (v 2))
          (c3 .stateTags (machK (v 0)) (specS (v 0)) (v 1))
          (c3 .stateTags (machK (v 0)) (specS (v 0)) (v 3)) (specA (v 0)))
        (getGuardX (machT (v 0))
          (c3 .stateControl (machK (v 0)) (specS (v 0)) (v 1))
          (letterSymX (specS (v 0)) (v 2))
          (c3 .stateControl (machK (v 0)) (specS (v 0)) (v 3))))
      falseE)

/-- `[spec, src, x, tgt]`. -/
def checkerGuardBody : E :=
  iteE (isZ (v 1))
    (iteE (andX (isZ (v 2)) (eqX (v 3) (N 1))) (c1 .prefixCode (N 0)) falseE)
    (iteE (andX (nzX (v 2)) (eqX (v 3) (N 1)))
      (c2 .simulationCode
        (list5 (list2 (N 0) (f0 (v 0))) (letterTagX (f0 (v 0)) (v 2)) nilE nilE
          (f2 (v 0)))
        truthE)
      falseE)

/-! ### Guard evaluation -/

def lookupX (vals i : E) : E := getDX vals i (N 0)

/-- `[vals, stack, op]`. -/
def stepBody : E :=
  iteE (isZ (f0 (v 2))) (consE (N 1) (v 1))
    (iteE (eqX (f0 (v 2)) (N 1))
      (consE (eqX (lookupX (v 0) (f1 (v 2))) (lookupX (v 0) (f2 (v 2)))) (v 1))
      (iteE (eqX (f0 (v 2)) (N 2))
        (consE (andX (nzX (lookupX (v 0) (f1 (v 2))))
          (andX (nzX (lookupX (v 0) (f2 (v 2))))
            (ltX (lookupX (v 0) (f1 (v 2))) (lookupX (v 0) (f2 (v 2)))))) (v 1))
        (iteE (eqX (f0 (v 2)) (N 3))
          (consE (isZ (headDX (v 1))) (tailE (v 1)))
          (iteE (eqX (f0 (v 2)) (N 4))
            (consE (andX (headDX (tailE (v 1))) (headDX (v 1))) (tailE (tailE (v 1))))
            (consE (N 0) (v 1))))))

/-- `[vals, prog]`. -/
def runBody : E :=
  .fold (lenX (v 1)) nilE (c3 .step (v 2) (v 1) (nthX (v 3) (v 0)))

/-- `[vals, prog]`. -/
def execBody : E := letE (c2 .run (v 0) (v 1)) (headDX (v 0))

def valuesX (c inp old new : E) : E := consE inp (appX old (appX new c))

/-- `[w, L, x, p, t]`. -/
def enabledBody : E :=
  c2 .exec
    (valuesX nilE (succE (modX (v 2) (v 1)))
      (c3 .denseValues (regCountX (v 0)) (v 1) (v 3))
      (c3 .denseValues (regCountX (v 0)) (v 1) (v 4)))
    (c4 .guardEntry (v 0) (c3 .denseControl (regCountX (v 0)) (v 1) (v 3))
      (divX (v 2) (v 1)) (c3 .denseControl (regCountX (v 0)) (v 1) (v 4)))

/-- `[spec, L, x, p, t]`. -/
def checkerEnabledBody : E :=
  c2 .exec
    (valuesX nilE (succE (modX (v 2) (v 1)))
      (c3 .denseValues (N 1) (v 1) (v 3)) (c3 .denseValues (N 1) (v 1) (v 4)))
    (c4 .checkerGuard (v 0) (c3 .denseControl (N 1) (v 1) (v 3))
      (divX (v 2) (v 1)) (c3 .denseControl (N 1) (v 1) (v 4)))

/-! ### The matrix -/

/-- `[w, L]`. -/
def sourceConfigsBody : E :=
  mulX (c1 .controlSize (v 0)) (powX (succE (v 1)) (regCountX (v 0)))

/-- `[w, L]`. -/
def pairConfigsBody : E :=
  addX (c2 .sourceConfigs (v 0) (v 1)) (mulX (N 2) (powX (succE (v 1)) (N 1)))

/-- `[w, L, x, p, t]`. -/
def pairTrBody : E :=
  letE (c2 .sourceConfigs (v 0) (v 1))
    (iteE (ltX (v 4) (v 0))
      (iteE (ltX (v 5) (v 0)) (c5 .enabled (v 1) (v 2) (v 3) (v 4) (v 5)) (N 0))
      (iteE (ltX (v 5) (v 0)) (N 0)
        (c5 .checkerEnabled (f0 (v 1)) (v 2) (v 3) (subX (v 4) (v 0))
          (subX (v 5) (v 0)))))

/-- `[w, L, i, j]`. -/
def squareEntryBody : E :=
  letE (c2 .pairConfigs (v 0) (v 1))
    (.fold (mulX (c1 .alphabetSize (v 1)) (v 2)) (N 0)
      (addX (v 1)
        (mulX
          (c5 .pairTr (v 3) (v 4) (v 0) (divX (v 5) (v 2)) (divX (v 6) (v 2)))
          (c5 .pairTr (v 3) (v 4) (v 0) (modX (v 5) (v 2)) (modX (v 6) (v 2))))))

/-! ### Boundary vectors -/

/-- `[w, n]`. -/
def finalEntryBody : E :=
  iteE (isZ (v 1)) (N 0)
    (getDX (machF (v 0)) (c3 .stateControl (machK (v 0)) (specS (v 0)) (v 1)) (N 0))

/-- `[w, L, n]`. -/
def configFinalBody : E :=
  c2 .finalEntry (v 0) (c3 .denseControl (regCountX (v 0)) (v 1) (v 2))

/-- `[w, L, n]`. -/
def pairInitBody : E :=
  letE (c2 .sourceConfigs (v 0) (v 1))
    (iteE (ltX (v 3) (v 0)) (isZ (v 3)) (isZ (subX (v 3) (v 0))))

/-- `[w, L, n]`. -/
def pairFinBody : E :=
  letE (c2 .sourceConfigs (v 0) (v 1))
    (iteE (ltX (v 3) (v 0)) (c3 .configFinal (v 1) (v 2) (v 3))
      (iteE (eqX (c3 .denseControl (N 1) (v 2) (subX (v 3) (v 0))) (N 1)) (N 2) (N 0)))

/-- `[x, y]`. -/
def signedProdBody : E :=
  iteE (isZ (v 0)) (N 0)
    (iteE (isZ (v 1)) (N 0) (iteE (eqX (v 0) (v 1)) (N 1) (N 2)))

/-- `[w, L, n]`. -/
def sqBody (g : MF) : E :=
  letE (c2 .pairConfigs (v 0) (v 1))
    (c2 .signedProd (c3 g (v 1) (v 2) (divX (v 3) (v 0)))
      (c3 g (v 1) (v 2) (modX (v 3) (v 0))))

/-- `[z, m]`. -/
def signedResBody : E :=
  iteE (isZ (v 0)) (N 0)
    (iteE (eqX (v 0) (N 1)) (modX (N 1) (v 1)) (modX (predE (v 1)) (v 1)))

/-- `[w, L, i, m]`. -/
def resBoundaryBody (g : MF) : E := c2 .signedRes (c3 g (v 0) (v 1) (v 2)) (v 3)

/-! ### Modular powers -/

/-- `Σ_{z < ne} term mod me`, accumulating the residue.  `me` and `term` live
under the loop binders. -/
def sumModX (ne me term : E) : E := .fold ne (N 0) (modX (addX (v 1) term) me)

/-- `[w, L, m, n, fuel, e, i, j]`. -/
def powerBody : E :=
  iteE (isZ (v 4)) (modX (eqX (v 6) (v 7)) (v 2))
    (iteE (isZ (v 5)) (modX (eqX (v 6) (v 7)) (v 2))
      (iteE (isZ (modX (v 5) (N 2)))
        (.call .msq [v 0, v 1, v 2, v 3, predE (v 4), divX (v 5) (N 2), v 6, v 7])
        (sumModX (v 3) (v 4)
          (mulX
            (.call .msq [v 2, v 3, v 4, v 5, predE (v 6), divX (v 7) (N 2), v 8, v 0])
            (modX (c4 .squareEntry (v 2) (v 3) (v 0) (v 9)) (v 4))))))

/-- `[w, L, m, n, fuel, e, x, y]`. -/
def msqBody : E :=
  sumModX (v 3) (v 4)
    (mulX (.call .power [v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 0])
      (.call .power [v 2, v 3, v 4, v 5, v 6, v 7, v 0, v 9]))

/-- `[w, L, m, n, e, j]`. -/
def resIBody : E :=
  sumModX (v 3) (v 4)
    (mulX (modX (c4 .initRes (v 2) (v 3) (v 0) (v 4)) (v 4))
      (.call .power [v 2, v 3, v 4, v 5, c1 .lg (v 6), v 6, v 0, v 7]))

/-- `[w, L, m, n, e]`. -/
def resJBody : E :=
  sumModX (v 3) (v 4)
    (mulX (.call .resI [v 2, v 3, v 4, v 5, v 6, v 0])
      (modX (c4 .finRes (v 2) (v 3) (v 0) (v 4)) (v 4)))

/-- `[w, L, m, n]`. -/
def residueBody : E :=
  sumModX (succE (v 1)) (v 4) (c5 .resJ (v 2) (v 3) (v 4) (v 5) (v 0))

/-- `[w, L, n, count]`. -/
def checkTBody : E :=
  .fold (v 3) (N 1)
    (iteE (isZ (c4 .residue (v 2) (v 3) (succE (v 0)) (v 4))) (v 1) (N 0))

/-! ### Cutoff and entry point -/

/-- `[n]`. -/
def formBoundBody : E :=
  mulX (mulX (succE (addX (v 0) (v 0))) (powX (N 3) (mulX (addX (v 0) (v 0)) (v 0))))
    (c1 .fact (succE (addX (v 0) (v 0))))

/-- `[q, k]`. -/
def configBoundBody : E :=
  mulX (mulX (v 0) (powX (succE (v 1)) (v 1))) (c1 .formBound (v 1))

/-- `[q1, k1, q2, k2]`. -/
def equivBBody : E := addX (c2 .configBound (v 2) (v 3)) (c2 .configBound (v 0) (v 1))

/-- `[w]`. -/
def decisionBody : E :=
  letE (c4 .equivB (c1 .controlSize (v 0)) (regCountX (v 0)) (N 2) (N 1))
    (letE (c2 .pairConfigs (v 1) (v 0))
      (c4 .checkT (v 2) (v 1) (mulX (v 0) (v 0))
        (mulX (N 4) (succE (mulX (succE (v 1))
          (addX (mulX (c1 .alphabetSize (v 2)) (v 1)) (N 2)))))))

/-- `[bits]`.  The parsed input is `[constants, a, machine]`. -/
def mainBody : E :=
  letE (c1 .pinput (v 0))
    (list1
      (iteE (leX (f1 (f0 (f2 (v 0)))) (mulX (N 2) (c1 .tableB (f2 (f2 (v 0))))))
        (letE (c1 .radius (f0 (v 0)))
          (c1 .decision
            (list3
              (list3 (succE (addX (v 0) (v 0))) (v 0) (c2 .anchors (v 0) (f0 (v 1))))
              (f1 (v 1)) (f2 (v 1)))))
        (N 0)))

/-! ### Arithmetic helpers -/

/-- `[b, e]`. -/
def powBody : E := .fold (v 1) (N 1) (mulX (v 1) (v 2))

/-- `[n]`. -/
def factBody : E := .fold (v 0) (N 1) (mulX (v 1) (succE (v 0)))

/-- `[e]`: `Nat.log2 e + 1`. -/
def lgBody : E :=
  iteE (ltX (v 0) (N 2)) (N 1) (succE (c1 .lg (divX (v 0) (N 2))))

/-- `[a, b]`. -/
def appendBody : E :=
  iteE (isNilE (v 0)) (v 1) (consE (headE (v 0)) (c2 .append (tailE (v 0)) (v 1)))

/-! ### The program -/

def arity : MF → ℕ
  | .len | .fact | .lg | .width | .pnat | .pbool | .pconst | .pconsts | .ptriple
  | .pprog | .prow | .psrow | .ptable | .pbools | .pmachine | .pinput
  | .rowB | .stateB | .tableB | .radius | .alphabetSize | .controlSize
  | .prefixCode | .oldCode | .newCode | .formBound | .decision | .main => 1
  | .add | .sub | .mul | .divmod | .pow | .append | .num | .anchors
  | .payloadSlot | .slotTag | .instructionCode | .translated | .simulationCode
  | .run | .exec | .sourceConfigs | .pairConfigs | .finalEntry | .signedProd
  | .signedRes | .configBound => 2
  | .stateControl | .stateTags | .denseControl | .denseValues | .canonicalCode
  | .step | .configFinal | .pairInit | .pairFin | .sqInit | .sqFin => 3
  | .stateDigit | .tagsZero | .denseDigit | .guardEntry | .checkerGuard
  | .squareEntry | .initRes | .finRes | .residue | .checkT | .equivB => 4
  | .equalityCode | .lessCode | .enabled | .checkerEnabled | .pairTr | .resJ => 5
  | .resI => 6
  | .power | .msq => 8

def body : MF → E
  | .add => addE 0 1
  | .sub => subE 0 1
  | .mul => mulE 0 1
  | .divmod => divModE 0 1
  | .len => lengthBody .len
  | .pow => powBody
  | .fact => factBody
  | .lg => lgBody
  | .append => appendBody
  | .width => widthBody
  | .num => numBody
  | .pnat => pnatBody
  | .pbool => pboolBody
  | .pconst => pconstBody
  | .pconsts => listBody .pconst .pconsts
  | .ptriple => seq3Body .pnat .pnat .pnat
  | .pprog => listBody .ptriple .pprog
  | .prow => listBody .pprog .prow
  | .psrow => listBody .prow .psrow
  | .ptable => listBody .psrow .ptable
  | .pbools => listBody .pbool .pbools
  | .pmachine => seq3Body .ptriple .pbools .ptable
  | .pinput => pinputBody
  | .rowB => sumBody .len
  | .stateB => sumBody .rowB
  | .tableB => sumBody .stateB
  | .radius => radiusBody
  | .anchors => anchorsBody
  | .stateControl => stateControlBody
  | .stateDigit => stateDigitBody
  | .stateTags => stateTagsBody
  | .tagsZero => tagsZeroBody
  | .alphabetSize => alphabetSizeBody
  | .controlSize => controlSizeBody
  | .denseControl => denseControlBody
  | .denseDigit => denseDigitBody
  | .denseValues => denseValuesBody
  | .equalityCode => equalityCodeBody
  | .lessCode => lessCodeBody
  | .canonicalCode => canonicalCodeBody
  | .prefixCode => prefixCodeBody
  | .oldCode => oldCodeBody
  | .newCode => newCodeBody
  | .payloadSlot => payloadSlotBody
  | .slotTag => slotTagBody
  | .instructionCode => instructionCodeBody
  | .translated => translatedBody
  | .simulationCode => simulationCodeBody
  | .guardEntry => guardEntryBody
  | .checkerGuard => checkerGuardBody
  | .step => stepBody
  | .run => runBody
  | .exec => execBody
  | .enabled => enabledBody
  | .checkerEnabled => checkerEnabledBody
  | .sourceConfigs => sourceConfigsBody
  | .pairConfigs => pairConfigsBody
  | .pairTr => pairTrBody
  | .squareEntry => squareEntryBody
  | .finalEntry => finalEntryBody
  | .configFinal => configFinalBody
  | .pairInit => pairInitBody
  | .pairFin => pairFinBody
  | .signedProd => signedProdBody
  | .sqInit => sqBody .pairInit
  | .sqFin => sqBody .pairFin
  | .signedRes => signedResBody
  | .initRes => resBoundaryBody .sqInit
  | .finRes => resBoundaryBody .sqFin
  | .power => powerBody
  | .msq => msqBody
  | .resI => resIBody
  | .resJ => resJBody
  | .residue => residueBody
  | .checkT => checkTBody
  | .formBound => formBoundBody
  | .configBound => configBoundBody
  | .equivB => equivBBody
  | .decision => decisionBody
  | .main => mainBody

def Dec : Program MF := ⟨arity, body, .main⟩

theorem body_allowed (f : MF) : Runtime.AllowedExpr (body f) := by
  cases f <;>
    simp [body, N, v, nilE, consE, headE, tailE, isNilE, isZ, succE, predE, iteE, letE, c1, c2, c3, c4, c5, addX, subX, mulX, divX, modX, lenX, powX, appX, list1, list2, list3, list5, f0, f1, f2, f3, f4, eqX, ltX, leX, andX, orX, nzX, nthX, getDX, headDX, revX, instrE, oneE, truthE, negC, andC, falseE, specS, specZ, specA, alphaA, machE, machQ, machK, machI, machF, machT, widthBody, numBody, pnatBody, pboolBody, listBody, pconstBody, seq3Body, pinputBody, sumBody, radiusBody, anchorsBody, stateControlBody, stateDigitBody, stateTagsBody, tagsZeroBody, letterSymX, letterTagX, alphabetSizeBody, controlSizeBody, regCountX, denseControlBody, denseDigitBody, denseValuesBody, equalityCodeBody, lessCodeBody, canonicalCodeBody, prefixCodeBody, envK, envS, envT, envO, envN, envA, oldCodeBody, newCodeBody, payloadSlotBody, slotTagBody, instructionCodeBody, translatedBody, simulationCodeBody, getGuardX, guardEntryBody, checkerGuardBody, lookupX, stepBody, runBody, execBody, valuesX, enabledBody, checkerEnabledBody, sourceConfigsBody, pairConfigsBody, pairTrBody, squareEntryBody, finalEntryBody, configFinalBody, pairInitBody, pairFinBody, signedProdBody, sqBody, signedResBody, resBoundaryBody, sumModX, powerBody, msqBody, resIBody, resJBody, residueBody, checkTBody, formBoundBody, configBoundBody, equivBBody, decisionBody, mainBody, powBody, factBody, lgBody, appendBody,
      addE, subE, mulE, divModE, divStepE, halfE, halfStepE, lengthBody,
      SB.fldE, SB.dropE, SB.nthE, SB.getDE, SN.divX, SN.modX,
      Runtime.AllowedExpr, Runtime.AllowedExprs, Runtime.AllowedOp]

theorem Dec_allowed : Runtime.AllowedProgram Dec :=
  Runtime.allowedProgram_of_bodies _ body_allowed

end RegisterAutomata.PSpace.Mem
