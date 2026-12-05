import RegisterAutomata.Wire.WireIntegerDecision

/-! Faithfulness of the input encoding `integerWire`.

The final decision theorems apply a function to `Encodable.encode (integerWire I)`.
This file proves that `integerWire` loses no semantic information and invents none:
`integerWire I = integerWire J` holds exactly when the alphabet size, the control
count, the register count, the named constants and the automaton of `I` and `J`
coincide. The only field of `IntegerInput` that is not recorded is `zeroName`, a
bookkeeping index which no semantic definition (`Unambiguous`, `Universal`) reads.
-/

namespace RegisterAutomata.WireAutomaton
open RegisterAutomata

/-! ## Unique decodability of postfix guard code -/

/-- Inverse of `PostfixGuard.slots`. -/
def slotTerm (k c n : Nat) : Option (Term k c) :=
  if n = 0 then some .input
  else if h : n - 1 < k then some (.old ⟨n - 1, h⟩)
  else if h : n - 1 - k < k then some (.new ⟨n - 1 - k, h⟩)
  else if h : n - 1 - k - k < c then some (.constant ⟨n - 1 - k - k, h⟩)
  else none

theorem slotTerm_slots {k c : Nat} (t : Term k c) :
    slotTerm k c (PostfixGuard.slots t) = some t := by
  cases t with
  | input => simp [slotTerm, PostfixGuard.slots]
  | old i =>
    have hi := i.isLt
    have h1 : ¬ (1 + i.val = 0) := by omega
    have h2 : 1 + i.val - 1 < k := by omega
    simp only [slotTerm, PostfixGuard.slots, h1, h2, dif_pos, if_false]
    congr 2
    exact Fin.ext (by simp)
  | new i =>
    have hi := i.isLt
    have h1 : ¬ (1 + k + i.val = 0) := by omega
    have h2 : ¬ (1 + k + i.val - 1 < k) := by omega
    have h3 : 1 + k + i.val - 1 - k < k := by omega
    simp only [slotTerm, PostfixGuard.slots, h1, h2, h3, dif_pos, dif_neg, if_false,
      not_false_eq_true]
    congr 2
    exact Fin.ext (by simp; omega)
  | constant i =>
    have hi := i.isLt
    have h1 : ¬ (1 + k + k + i.val = 0) := by omega
    have h2 : ¬ (1 + k + k + i.val - 1 < k) := by omega
    have h3 : ¬ (1 + k + k + i.val - 1 - k < k) := by omega
    have h4 : 1 + k + k + i.val - 1 - k - k < c := by omega
    simp only [slotTerm, PostfixGuard.slots, h1, h2, h3, h4, dif_pos, dif_neg, if_false,
      not_false_eq_true]
    congr 2
    exact Fin.ext (by simp; omega)

/-- One step of the stack decoder; the inverse of `PostfixGuard.step` on compiled code. -/
def decodeOp {k c : Nat} (stack : List (Guard k c)) (op : PostfixGuard.Instruction) :
    Option (List (Guard k c)) :=
  if op.1 = 0 then some (.truth :: stack)
  else if op.1 = 1 then
    match slotTerm k c op.2.1, slotTerm k c op.2.2 with
    | some s, some t => some (.equal s t :: stack)
    | _, _ => none
  else if op.1 = 2 then
    match slotTerm k c op.2.1, slotTerm k c op.2.2 with
    | some s, some t => some (.less s t :: stack)
    | _, _ => none
  else if op.1 = 3 then
    match stack with
    | g :: rest => some (.neg g :: rest)
    | [] => none
  else if op.1 = 4 then
    match stack with
    | h :: g :: rest => some (.conj g h :: rest)
    | _ => none
  else none

def decodeRun {k c : Nat} : List PostfixGuard.Instruction → List (Guard k c) →
    Option (List (Guard k c))
  | [], stack => some stack
  | op :: ops, stack =>
    match decodeOp stack op with
    | some stack' => decodeRun ops stack'
    | none => none

theorem decodeRun_append {k c : Nat} (l r : List PostfixGuard.Instruction)
    (stack : List (Guard k c)) :
    decodeRun (l ++ r) stack = (decodeRun l stack).bind (decodeRun r) := by
  induction l generalizing stack with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.cons_append, decodeRun]
    cases decodeOp stack op <;> simp [ih]

theorem decodeRun_compile {k c : Nat} (g : Guard k c) (stack : List (Guard k c)) :
    decodeRun (PostfixGuard.compile PostfixGuard.slots g) stack = some (g :: stack) := by
  induction g generalizing stack with
  | truth => simp [PostfixGuard.compile, decodeRun, decodeOp]
  | equal s t =>
    simp [PostfixGuard.compile, decodeRun, decodeOp, slotTerm_slots]
  | less s t =>
    simp [PostfixGuard.compile, decodeRun, decodeOp, slotTerm_slots]
  | neg g ih =>
    rw [PostfixGuard.compile, decodeRun_append, ih]
    simp [decodeRun, decodeOp]
  | conj g h ihg ihh =>
    rw [PostfixGuard.compile, decodeRun_append, decodeRun_append, ihg]
    simp only [Option.bind_some]
    rw [ihh]
    simp [decodeRun, decodeOp]

/-- Postfix guard compilation is injective. -/
theorem compile_injective {k c : Nat} {g h : Guard k c}
    (e : PostfixGuard.compile PostfixGuard.slots g =
      PostfixGuard.compile PostfixGuard.slots h) : g = h := by
  have h1 := decodeRun_compile g []
  have h2 := decodeRun_compile h []
  rw [e, h2] at h1
  exact (List.cons.inj (Option.some.inj h1)).1.symm

/-! ## The guard table determines the guards -/

theorem encodeTable_injective {a q k c : Nat} {A B : Automaton a q k c}
    (e : encodeTable A = encodeTable B) : A.guard = B.guard := by
  unfold encodeTable at e
  have e1 := List.ofFn_inj.mp e
  funext s x t
  have e2 := congrFun e1 s
  have e3 := List.ofFn_inj.mp e2
  have e4 := congrFun e3 x
  have e5 := List.ofFn_inj.mp e4
  exact compile_injective (congrFun e5 t)

/-! ## Constants -/

theorem signedConstant_injective : Function.Injective signedConstant := by
  intro x y h
  unfold signedConstant at h
  simp only [Prod.mk.injEq, decide_eq_decide] at h
  obtain ⟨h1, h2⟩ := h
  omega

/-! ## Semantic data and the faithfulness theorem -/

/-- Exactly the part of `IntegerInput` that the semantics reads. -/
structure SemanticData where
  alphabetSize : Nat
  controlSize : Nat
  registerCount : Nat
  namedConstantCount : Nat
  constants : Fin namedConstantCount → Int
  automaton : Automaton alphabetSize controlSize registerCount namedConstantCount

def _root_.RegisterAutomata.IntegerInput.toData (I : IntegerInput) : SemanticData :=
  ⟨I.alphabetSize, I.controlSize, I.registerCount, I.namedConstantCount,
    I.constants, I.automaton⟩

theorem integerWire_eq_iff (I J : IntegerInput) :
    integerWire I = integerWire J ↔ I.toData = J.toData := by
  constructor
  · intro h
    rcases I with ⟨a, q, k, c, hne, cs, z, hz, A⟩
    rcases J with ⟨a', q', k', c', hne', cs', z', hz', A'⟩
    simp only [integerWire, sourceConstants, encodeSource, Prod.mk.injEq] at h
    obtain ⟨hcs, ha, ⟨hqkI, hfin, htab⟩⟩ := h
    obtain ⟨hq, hk, hinit⟩ := hqkI
    have hc : c = c' := by
      simpa using congrArg List.length hcs
    subst ha hq hk hc
    have hcs2 : cs = cs' := by
      funext j
      exact signedConstant_injective (congrFun (List.ofFn_inj.mp hcs) j)
    have hfin2 : A.final = A'.final := List.ofFn_inj.mp hfin
    have hgd : A.guard = A'.guard := encodeTable_injective htab
    have hinit2 : A.initial = A'.initial := Fin.ext hinit
    subst hcs2
    cases A
    cases A'
    simp only at hfin2 hgd hinit2
    subst hfin2 hgd hinit2
    rfl
  · intro h
    rcases I with ⟨a, q, k, c, hne, cs, z, hz, A⟩
    rcases J with ⟨a', q', k', c', hne', cs', z', hz', A'⟩
    simp only [IntegerInput.toData, SemanticData.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, hcs, hA⟩ := h
    have hcs2 := eq_of_heq hcs
    have hA2 := eq_of_heq hA
    subst hcs2 hA2
    rfl

/-- The wire determines everything the question depends on. -/
theorem integerWire_determines_unambiguous {I J : IntegerInput}
    (h : integerWire I = integerWire J) : I.Unambiguous ↔ J.Unambiguous := by
  have hd := (integerWire_eq_iff I J).mp h
  rcases I with ⟨a, q, k, c, hne, cs, z, hz, A⟩
  rcases J with ⟨a', q', k', c', hne', cs', z', hz', A'⟩
  simp only [IntegerInput.toData, SemanticData.mk.injEq] at hd
  obtain ⟨rfl, rfl, rfl, rfl, hcs, hA⟩ := hd
  have hcs2 := eq_of_heq hcs
  have hA2 := eq_of_heq hA
  subst hcs2 hA2
  exact Iff.rfl

theorem integerWire_determines_universal {I J : IntegerInput}
    (h : integerWire I = integerWire J) : I.Universal ↔ J.Universal := by
  have hd := (integerWire_eq_iff I J).mp h
  rcases I with ⟨a, q, k, c, hne, cs, z, hz, A⟩
  rcases J with ⟨a', q', k', c', hne', cs', z', hz', A'⟩
  simp only [IntegerInput.toData, SemanticData.mk.injEq] at hd
  obtain ⟨rfl, rfl, rfl, rfl, hcs, hA⟩ := hd
  have hcs2 := eq_of_heq hcs
  have hA2 := eq_of_heq hA
  subst hcs2 hA2
  exact Iff.rfl

end RegisterAutomata.WireAutomaton
