import RegisterAutomata.Wire.WireTranslate

namespace RegisterAutomata.WireAutomaton

def truthCode : Program := [(0,0,0)]
def eqCode (s t : Nat) : Program := [(1,s,t)]
def ltCode (s t : Nat) : Program := [(2,s,t)]
def negCode (g : Program) : Program := g ++ [(3,0,0)]
def andCode (g h : Program) : Program := g ++ h ++ [(4,0,0)]
def falseCode : Program := negCode truthCode
def orCode (g h : Program) : Program := negCode (andCode (negCode g) (negCode h))
def allCodes (gs : List Program) : Program := gs.foldr andCode truthCode
def anyCodes (gs : List Program) : Program := gs.foldr orCode falseCode

theorem eqCode_primrec : Primrec₂ eqCode :=
  Primrec.list_cons.comp ((Primrec.const 1).pair (Primrec.fst.pair Primrec.snd))
    (Primrec.const [])

theorem ltCode_primrec : Primrec₂ ltCode :=
  Primrec.list_cons.comp ((Primrec.const 2).pair (Primrec.fst.pair Primrec.snd))
    (Primrec.const [])

theorem negCode_primrec : Primrec negCode :=
  Primrec.list_append.comp Primrec.id (Primrec.const [(3,0,0)])

theorem andCode_primrec : Primrec₂ andCode :=
  Primrec.list_append.comp (Primrec.list_append.comp Primrec.fst Primrec.snd)
    (Primrec.const [(4,0,0)])

theorem orCode_primrec : Primrec₂ orCode :=
  negCode_primrec.comp (andCode_primrec.comp
    (negCode_primrec.comp Primrec.fst) (negCode_primrec.comp Primrec.snd))

theorem allCodes_primrec : Primrec allCodes := by
  have hstep : Primrec₂ (fun (_ : List Program) (p : Program × Program) => andCode p.1 p.2) :=
    andCode_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const truthCode) hstep

theorem anyCodes_primrec : Primrec anyCodes := by
  have hstep : Primrec₂ (fun (_ : List Program) (p : Program × Program) => orCode p.1 p.2) :=
    orCode_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const falseCode) hstep

theorem code_false {k c : Nat} : falseCode =
    PostfixGuard.compile PostfixGuard.slots (Prefix.falseGuard : Guard k c) := rfl

theorem code_or {k c : Nat} (g h : Guard k c) :
    orCode (PostfixGuard.compile PostfixGuard.slots g)
      (PostfixGuard.compile PostfixGuard.slots h) =
        PostfixGuard.compile PostfixGuard.slots (Prefix.orGuard g h) := rfl

theorem code_all_list {k c : Nat} (gs : List (Guard k c)) :
    allCodes (gs.map (PostfixGuard.compile PostfixGuard.slots)) =
      PostfixGuard.compile PostfixGuard.slots (gs.foldr Guard.conj .truth) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change andCode (PostfixGuard.compile PostfixGuard.slots g)
      (allCodes (gs.map (PostfixGuard.compile PostfixGuard.slots))) = _
    rw [ih]
    rfl

theorem code_any_list {k c : Nat} (gs : List (Guard k c)) :
    anyCodes (gs.map (PostfixGuard.compile PostfixGuard.slots)) =
      PostfixGuard.compile PostfixGuard.slots (gs.foldr Prefix.orGuard Prefix.falseGuard) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change orCode (PostfixGuard.compile PostfixGuard.slots g)
      (anyCodes (gs.map (PostfixGuard.compile PostfixGuard.slots))) = _
    rw [ih]
    rfl

theorem code_all {n k c : Nat} (f : Fin n → Guard k c) :
    allCodes (List.ofFn fun i => PostfixGuard.compile PostfixGuard.slots (f i)) =
      PostfixGuard.compile PostfixGuard.slots (Prefix.allGuards f) := by
  simpa only [Prefix.allGuards, List.map_ofFn, Function.comp_def] using code_all_list (List.ofFn f)

theorem code_any {n k c : Nat} (f : Fin n → Guard k c) :
    anyCodes (List.ofFn fun i => PostfixGuard.compile PostfixGuard.slots (f i)) =
      PostfixGuard.compile PostfixGuard.slots (Prefix.anyGuards f) := by
  simpa only [Prefix.anyGuards, List.map_ofFn, Function.comp_def] using code_any_list (List.ofFn f)

theorem range_map_ofFn {X : Type} (n : Nat) (f : Nat → X) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem <;> simp

end RegisterAutomata.WireAutomaton
