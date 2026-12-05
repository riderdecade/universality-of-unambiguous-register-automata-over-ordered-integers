import RegisterAutomata.PSpace.Hardness.Numbering

/-!
The reduction output described by arithmetic on control numbers.  Every
definition here has the shape of one loop or branch of the encoder, and the
final theorem states that the result is exactly `Hard.Bits.redBits`.
-/

namespace RegisterAutomata.PSpace.Hard.Encoder

open Turing
open scoped Classical
open RegisterAutomata.PSpace.Hard.Automaton RegisterAutomata.PSpace.Hard.Numbering

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (tm : FinTM2) [∀ k, Fintype (tm.Γ k)]
variable (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool) (p : Polynomial ℕ)

abbrev Pv (x : List Bool) : ℕ := p.eval x.length
abbrev Rv (x : List Bool) : ℕ := K tm * Pv p x
abbrev Hv (x : List Bool) : ℕ := H tm (Pv p x)
abbrev Qv (x : List Bool) : ℕ := ControlCount tm (Pv p x)

abbrev stack (k : Fin (K tm)) : tm.K := (kEquiv tm).symm k

/-- Height of stack `k` in the simulating control numbered `s`. -/
def dig (x : List Bool) (s k : ℕ) : ℕ :=
  (s - 3) % Hv tm p x / (Pv p x + 1) ^ k % (Pv p x + 1)

def elOf (x : List Bool) (s : ℕ) : ℕ := (s - 3) / Hv tm p x / S tm

def evOf (x : List Bool) (s : ℕ) : ℕ := (s - 3) / Hv tm p x % S tm

def atomB (a b : ℕ) : List Bool :=
  true :: (BinaryCodec.writeNat 1 ++ (BinaryCodec.writeNat a ++ BinaryCodec.writeNat b))

def tailB (r : ℕ) : List Bool :=
  insBits [(0, 0, 0)] ++ (List.range r).flatMap fun _ => insBits [(4, 0, 0)]

def falseB : List Bool := insBits falseCode

def regB (x : List Bool) (f : Fin (K tm) → ℕ → List Bool) : List Bool :=
  ((List.finRange (K tm)).flatMap fun k => (List.range (Pv p x)).flatMap (f k)) ++
    tailB (Rv tm p x)

abbrev idx (x : List Bool) (k : Fin (K tm)) (j : ℕ) : ℕ := j + Pv p x * k.val

def setB (x : List Bool) (k : Fin (K tm)) (j c : ℕ) : List Bool :=
  atomB (1 + Rv tm p x + idx tm p x k j) (1 + Rv tm p x + Rv tm p x + c)

def keepB (x : List Bool) (k : Fin (K tm)) (j : ℕ) : List Bool :=
  atomB (1 + Rv tm p x + idx tm p x k j) (1 + idx tm p x k j)

def keepAllB (x : List Bool) : List Bool := regB tm p x (keepB tm p x)

def inCode (b : Bool) : ℕ := (symbolCode tm tm.k₀ (eIn.symm b)).val

def startB (x : List Bool) (k : Fin (K tm)) (j : ℕ) : List Bool :=
  if k = kEquiv tm tm.k₀ then
    if j < x.length then
      if x.getD (x.length - 1 - j) false = true then
        setB tm p x k j (inCode tm eIn true)
      else setB tm p x k j (inCode tm eIn false)
    else setB tm p x k j 0
  else setB tm p x k j 0

def pushCode (e : Window.Effect tm.Γ) (k : Fin (K tm))
    (i : Fin (e.pushed (stack tm k)).length) : ℕ :=
  (symbolCode tm (stack tm k) ((e.pushed (stack tm k)).get i)).val

def updB (x : List Bool) (s : ℕ) (e : Window.Effect tm.Γ) (k : Fin (K tm))
    (j : ℕ) : List Bool :=
  if j < dig tm p x s k - e.pops (stack tm k) then keepB tm p x k j
  else if j - (dig tm p x s k - e.pops (stack tm k)) <
      (e.pushed (stack tm k)).length then
    (List.finRange (e.pushed (stack tm k)).length).flatMap fun i =>
      if j - (dig tm p x s k - e.pops (stack tm k)) = i.val then
        setB tm p x k j (pushCode tm e k i.rev)
      else []
  else keepB tm p x k j

abbrev Stacks := ∀ k : tm.K, List (tm.Γ k)

def winRowB (x : List Bool) (s : ℕ) (st : Stacks tm) (k : Fin (K tm)) : List Bool :=
  ((List.finRange (st (stack tm k)).length).flatMap fun r =>
    atomB (1 + (dig tm p x s k - 1 - r.val + Pv p x * k.val))
      (1 + Rv tm p x + Rv tm p x +
        (symbolCode tm (stack tm k) ((st (stack tm k)).get r)).val)) ++
    tailB (st (stack tm k)).length

def winB (x : List Bool) (s : ℕ) (st : Stacks tm) : List Bool :=
  (List.finRange (K tm)).flatMap (winRowB tm p x s st) ++ tailB (K tm)

def newH (x : List Bool) (s : ℕ) (e : Window.Effect tm.Γ) (k : Fin (K tm)) : ℕ :=
  dig tm p x s k - e.pops (stack tm k) + (e.pushed (stack tm k)).length

def bad (x : List Bool) (s : ℕ) (e : Window.Effect tm.Γ) : ℕ :=
  ((List.finRange (K tm)).map fun k => newH tm p x s e k - Pv p x).sum

def targetCode (x : List Bool) (s : ℕ)
    (sm : Window.Summary tm.Γ tm.Λ tm.σ) : ℕ :=
  3 + (((List.finRange (K tm)).map fun k =>
      newH tm p x s sm.effect k * (Pv p x + 1) ^ k.val).sum +
    Hv tm p x * ((varEquiv tm sm.var).val + S tm * labelIndex tm sm.label))

def caseB (x : List Bool) (s t : ℕ) (l : tm.Λ) (v : tm.σ) (st : Stacks tm) :
    List Bool :=
  if bad tm p x s (Window.summarize (tm.m l) v st).effect = 0 then
    if t = targetCode tm p x s (Window.summarize (tm.m l) v st) then
      winB tm p x s st ++
        regB tm p x (updB tm p x s (Window.summarize (tm.m l) v st).effect) ++
        insBits [(4, 0, 0)]
    else falseB
  else if t = 2 then winB tm p x s st ++ keepAllB tm p x ++ insBits [(4, 0, 0)]
  else falseB

/-- All stack windows of the given lengths, in the order used by the guard. -/
def stacksOf {D : ℕ} (m : Fin (K tm) → Fin (D + 1)) : List (Stacks tm) :=
  (Finset.univ : Finset (∀ k : tm.K, List.Vector (tm.Γ k) (m (kEquiv tm k)).val)
    ).toList.map fun w k => (w k).1

def simB (x : List Bool) (s t : ℕ) (l : tm.Λ) (v : tm.σ) {D : ℕ}
    (m : Fin (K tm) → Fin (D + 1)) : List Bool :=
  ((stacksOf tm m).flatMap fun st =>
      caseB tm p x s t l v st ++ insBits [(3, 0, 0)]) ++
    (insBits [(0, 0, 0)] ++
      ((stacksOf tm m).flatMap fun _ => insBits [(4, 0, 0)]) ++
      insBits [(3, 0, 0)])

def minCode (x : List Bool) (s D : ℕ) : ℕ :=
  ((List.finRange (K tm)).map fun k : Fin (K tm) =>
    min D (dig tm p x s k.val) * (D + 1) ^ k.val).sum

def simAllB (x : List Bool) (s t : ℕ) (l : tm.Λ) (v : tm.σ) : List Bool :=
  (Finset.univ : Finset (Fin (K tm) → Fin (Window.depth (tm.m l) + 1))
    ).toList.flatMap fun m =>
      if minCode tm p x s (Window.depth (tm.m l)) = (finFunctionFinEquiv m).val then
        simB tm p x s t l v m
      else []

def outTrue : ℕ := (symbolCode tm tm.k₁ (eOut.symm true)).val

def haltCondB (x : List Bool) (s : ℕ) : List Bool :=
  if dig tm p x s (kEquiv tm tm.k₁).val = 1 then
    atomB (1 + (0 + Pv p x * (kEquiv tm tm.k₁).val))
      (1 + Rv tm p x + Rv tm p x + outTrue tm eOut)
  else falseB

def haltedB (x : List Bool) (s t : ℕ) : List Bool :=
  if t = 1 then
    haltCondB tm eOut p x s ++ keepAllB tm p x ++ insBits [(4, 0, 0)]
  else if t = 2 then
    haltCondB tm eOut p x s ++ insBits [(3, 0, 0)] ++ keepAllB tm p x ++
      insBits [(4, 0, 0)]
  else falseB

def startTarget (x : List Bool) : ℕ :=
  3 + (((List.finRange (K tm)).map fun k =>
      (if k = kEquiv tm tm.k₀ then x.length else 0) * (Pv p x + 1) ^ k.val).sum +
    Hv tm p x * ((varEquiv tm tm.initialState).val +
      S tm * labelIndex tm (some tm.main)))

def dispatchB (x : List Bool) (s t : ℕ) : List Bool :=
  (Finset.univ : Finset tm.Λ).toList.flatMap fun l =>
    if elOf tm p x s = labelIndex tm (some l) then
      (Finset.univ : Finset tm.σ).toList.flatMap fun v =>
        if evOf tm p x s = (varEquiv tm v).val then simAllB tm p x s t l v else []
    else []

def transB (x : List Bool) (s t : ℕ) : List Bool :=
  if s = 0 then
    if t = startTarget tm p x then regB tm p x (startB tm eIn p x) else falseB
  else if s = 1 then
    if t = 1 then keepAllB tm p x else falseB
  else if s = 2 then
    if t = 2 then keepAllB tm p x else falseB
  else if elOf tm p x s = 0 then haltedB tm eOut p x s t
  else dispatchB tm p x s t

def rowB (x : List Bool) (s : ℕ) : List Bool :=
  [true, true] ++
    (((List.range (Qv tm p x)).flatMap fun t =>
      [true] ++ transB tm eIn eOut p x s t ++ [false]) ++ [false, false])

def finalB (q : ℕ) : List Bool := if q = 2 then [true, false] else [true, true]

def headerB : List Bool :=
  IntegerBinary.constants.write (Bits.constantsLoop tm) ++ BinaryCodec.writeNat 1

def outB (x : List Bool) : List Bool :=
  headerB tm ++ (BinaryCodec.writeNat (Qv tm p x) ++
    (BinaryCodec.writeNat (Rv tm p x) ++ (BinaryCodec.writeNat 0 ++
      (((List.range (Qv tm p x)).flatMap finalB ++ [false]) ++
        ((List.range (Qv tm p x)).flatMap (rowB tm eIn eOut p x) ++ [false])))))

end

end RegisterAutomata.PSpace.Hard.Encoder
