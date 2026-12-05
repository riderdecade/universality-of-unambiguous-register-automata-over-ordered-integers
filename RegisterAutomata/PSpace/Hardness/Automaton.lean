import RegisterAutomata.PSpace.Hardness.Window
import RegisterAutomata.PSpace.Sanity
import Mathlib.Data.Fintype.Vector

namespace RegisterAutomata.PSpace.Hard.Automaton

open Turing
open scoped Classical

noncomputable section

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-! The finite control and register names used by the hardness reduction. -/

inductive Control (tm : FinTM2) (P : ℕ) where
  | start
  | accept
  | reject
  | sim (label : Option tm.Λ) (var : tm.σ) (height : ∀ _k : tm.K, Fin (P + 1))
  deriving Fintype

abbrev Register (tm : FinTM2) (P : ℕ) := Σ _k : tm.K, Fin P

def alphabetBound (tm : FinTM2) [∀ k, Fintype (tm.Γ k)] : ℕ :=
  1 + Finset.univ.sup (fun k : tm.K => Fintype.card (tm.Γ k))

theorem alphabet_card_lt_bound (tm : FinTM2) [∀ k, Fintype (tm.Γ k)] (k : tm.K) :
    Fintype.card (tm.Γ k) < alphabetBound tm := by
  unfold alphabetBound
  have hle : Fintype.card (tm.Γ k) ≤
      Finset.univ.sup (fun j : tm.K => Fintype.card (tm.Γ j)) := by
    exact Finset.le_sup (s := Finset.univ) (f := fun j : tm.K => Fintype.card (tm.Γ j))
      (Finset.mem_univ k)
  omega

def symbolCode (tm : FinTM2) [∀ k, Fintype (tm.Γ k)] (k : tm.K) (a : tm.Γ k) :
    Fin (alphabetBound tm) :=
  ⟨(Fintype.equivFin (tm.Γ k)) a,
    (Fintype.equivFin (tm.Γ k) a).isLt.trans (alphabet_card_lt_bound tm k)⟩

def kEquiv (tm : FinTM2) : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin _
def labelEquiv (tm : FinTM2) : tm.Λ ≃ Fin (Fintype.card tm.Λ) := Fintype.equivFin _
def varEquiv (tm : FinTM2) : tm.σ ≃ Fin (Fintype.card tm.σ) := Fintype.equivFin _

def heightEquiv (tm : FinTM2) (P : ℕ) :
    (∀ _k : tm.K, Fin (P + 1)) ≃ Fin ((P + 1) ^ Fintype.card tm.K) :=
  (Equiv.arrowCongr (kEquiv tm) (Equiv.refl (Fin (P + 1)))).trans finFunctionFinEquiv

def registerEquiv (tm : FinTM2) (P : ℕ) :
    Register tm P ≃ Fin (Fintype.card tm.K * P) :=
  (Equiv.sigmaEquivProd tm.K (Fin P)).trans
    ((Equiv.prodCongr (kEquiv tm) (Equiv.refl (Fin P))).trans finProdFinEquiv)

def controlShapeEquiv (tm : FinTM2) (P : ℕ) :
    Control tm P ≃ Fin 3 ⊕ ((Option tm.Λ × tm.σ) × (∀ _k : tm.K, Fin (P + 1))) where
  toFun
    | .start => .inl ⟨0, by omega⟩
    | .accept => .inl ⟨1, by omega⟩
    | .reject => .inl ⟨2, by omega⟩
    | .sim l v h => .inr ((l, v), h)
  invFun
    | .inl i => if i = 0 then .start else if i = 1 then .accept else .reject
    | .inr ((l, v), h) => .sim l v h
  left_inv x := by
    cases x <;> simp
  right_inv x := by
    rcases x with i | x
    · fin_cases i <;> simp
    · rcases x with ⟨⟨l, v⟩, h⟩
      rfl

abbrev ControlCount (tm : FinTM2) (P : ℕ) :=
  3 + (Fintype.card tm.Λ + 1) * Fintype.card tm.σ *
    ((P + 1) ^ Fintype.card tm.K)

def controlEquiv (tm : FinTM2) (P : ℕ) : Control tm P ≃ Fin (ControlCount tm P) := by
  let el : Option tm.Λ ≃ Fin (Fintype.card tm.Λ + 1) :=
    (Equiv.optionCongr (labelEquiv tm)).trans (finSuccEquiv _).symm
  let ev : tm.σ ≃ Fin (Fintype.card tm.σ) := varEquiv tm
  let elv : Option tm.Λ × tm.σ ≃
      Fin ((Fintype.card tm.Λ + 1) * Fintype.card tm.σ) :=
    (el.prodCongr ev).trans finProdFinEquiv
  let es : (Option tm.Λ × tm.σ) × (∀ _k : tm.K, Fin (P + 1)) ≃
      Fin (((Fintype.card tm.Λ + 1) * Fintype.card tm.σ) *
        ((P + 1) ^ Fintype.card tm.K)) :=
    (elv.prodCongr (heightEquiv tm P)).trans finProdFinEquiv
  exact (controlShapeEquiv tm P).trans
    ((Equiv.sumCongr (Equiv.refl (Fin 3)) es).trans finSumFinEquiv)

abbrev G (tm : FinTM2) [∀ k, Fintype (tm.Γ k)] := alphabetBound tm
abbrev Q (tm : FinTM2) (P : ℕ) := ControlCount tm P
abbrev R (tm : FinTM2) (P : ℕ) := Fintype.card tm.K * P

def constants (tm : FinTM2) [∀ k, Fintype (tm.Γ k)] : Fin (G tm) → ℤ :=
  fun i => (i : ℕ)

def all {k c : ℕ} : List (Guard k c) → Guard k c
  | [] => .truth
  | g :: gs => .conj g (all gs)

def any {k c : ℕ} (gs : List (Guard k c)) : Guard k c :=
  .neg (all (gs.map Guard.neg))

def falseGuard {k c : ℕ} : Guard k c := .neg .truth

def keepRegister {k c : ℕ} (i : Fin k) : Guard k c :=
  .equal (.new i) (.old i)

def keepAll {k c : ℕ} : Guard k c :=
  all (List.ofFn fun i : Fin k => keepRegister (c := c) i)

def setRegister {k c : ℕ} (i : Fin k) (z : Fin c) : Guard k c :=
  .equal (.new i) (.constant z)

@[reducible] noncomputable def alphabetFintypes (tm : FinTM2) (hfinite : FiniteAlphabets tm) :
    ∀ k, Fintype (tm.Γ k) :=
  fun k => @Fintype.ofFinite (tm.Γ k) (hfinite k)

variable (tm : FinTM2) [∀ k, Fintype (tm.Γ k)]

def zeroCode : Fin (G tm) := ⟨0, by unfold G alphabetBound; omega⟩

def registerIndex {P : ℕ} (k : tm.K) (j : Fin P) : Fin (R tm P) :=
  registerEquiv tm P ⟨k, j⟩

def initialHeight (P : ℕ) (n : ℕ) (hn : n ≤ P) : ∀ _k : tm.K, Fin (P + 1) :=
  fun k => if k = tm.k₀ then ⟨n, by omega⟩ else 0

def inputRegisterValue (eIn : tm.Γ tm.k₀ ≃ Bool) (P : ℕ) (x : List Bool)
    (r : Register tm P) : Fin (G tm) :=
  if hk : r.1 = tm.k₀ then
    if hj : r.2.val < x.length then
      symbolCode tm tm.k₀ (eIn.symm (x.get ⟨x.length - 1 - r.2.val, by omega⟩))
    else zeroCode tm
  else zeroCode tm

def startGuard (eIn : tm.Γ tm.k₀ ≃ Bool) (P : ℕ) (x : List Bool) :
    Guard (R tm P) (G tm) :=
  all (List.ofFn fun i : Fin (R tm P) =>
    let r := (registerEquiv tm P).symm i
    setRegister i (inputRegisterValue tm eIn P x r))

theorem input_length_le_bound (eIn : tm.Γ tm.k₀ ≃ Bool)
    (eOut : tm.Γ tm.k₁ ≃ Bool) (p : Polynomial ℕ) (yes : List Bool → Prop)
    (hdec : DecidesInSpace tm eIn eOut p (fun _ => True) yes)
    (x : List Bool) : x.length ≤ p.eval x.length := by
  have hs := (hdec x trivial).2 0 (initList tm (x.map eIn.symm)) rfl
  rw [cfgSpace_initList, List.length_map] at hs
  exact hs

abbrev Windows (tm : FinTM2) [∀ k, Fintype (tm.Γ k)] (D : ℕ)
    {P : ℕ} (h : ∀ k : tm.K, Fin (P + 1)) :=
  ∀ k : tm.K, List.Vector (tm.Γ k) (min D (h k).val)

def windowStacks {P D : ℕ} {h : ∀ k : tm.K, Fin (P + 1)}
    (w : Windows tm D h) : ∀ k, List (tm.Γ k) :=
  fun k => (w k).1

def windowRowGuard {P D : ℕ} (h : ∀ k : tm.K, Fin (P + 1))
    (w : Windows tm D h) (stack : tm.K) : Guard (R tm P) (G tm) :=
  all (List.ofFn fun r : Fin (min D (h stack).val) =>
      let j : Fin P := ⟨(h stack).val - 1 - r.val, by
        have hr := r.isLt
        have hh := (h stack).isLt
        omega⟩
      .equal (.old (registerIndex tm stack j))
        (.constant (symbolCode tm stack ((w stack).get r))))

def windowGuard {P D : ℕ} (h : ∀ k : tm.K, Fin (P + 1))
    (w : Windows tm D h) : Guard (R tm P) (G tm) :=
  all (List.ofFn fun k : Fin (Fintype.card tm.K) =>
    windowRowGuard tm h w ((kEquiv tm).symm k))

def updatedHeight {P : ℕ} (h : ∀ k : tm.K, Fin (P + 1))
    (e : Window.Effect tm.Γ) (hok : ∀ k, (h k).val - e.pops k + (e.pushed k).length ≤ P) :
    ∀ k : tm.K, Fin (P + 1) :=
  fun k => ⟨h k - e.pops k + (e.pushed k).length, by have := hok k; omega⟩

@[irreducible] def updatedRegisterAtom {P : ℕ} (h : ∀ k : tm.K, Fin (P + 1))
    (e : Window.Effect tm.Γ) : Register tm P → Guard (R tm P) (G tm) :=
  fun r => match r with
  | ⟨k, j⟩ =>
      let surviving := (h k).val - e.pops k
      if hj : j.val < surviving then
        keepRegister (registerIndex tm k j)
      else if hp : j.val - surviving < (e.pushed k).length then
        let index := (e.pushed k).length - 1 - (j.val - surviving)
        let hi : index < (e.pushed k).length := by omega
        let a := List.get (e.pushed k) { val := index, isLt := hi }
        setRegister (registerIndex tm k j) (symbolCode tm k a)
      else keepRegister (registerIndex tm k j)

def updatedRegisterGuard {P : ℕ} (h : ∀ k : tm.K, Fin (P + 1))
    (e : Window.Effect tm.Γ) : Guard (R tm P) (G tm) :=
  all (List.ofFn fun i : Fin (R tm P) =>
    updatedRegisterAtom tm h e ((registerEquiv tm P).symm i))

def summaryFor {P : ℕ} (l : tm.Λ) (v : tm.σ)
    (h : ∀ k : tm.K, Fin (P + 1)) (w : Windows tm (Window.depth (tm.m l)) h) :
    Window.Summary tm.Γ tm.Λ tm.σ :=
  Window.summarize (tm.m l) v (windowStacks tm w)

def simulationCaseGuard {P : ℕ} (l : tm.Λ) (v : tm.σ)
    (h : ∀ k : tm.K, Fin (P + 1)) (target : Control tm P)
    (w : Windows tm (Window.depth (tm.m l)) h) : Guard (R tm P) (G tm) :=
  let s := summaryFor tm l v h w
  if hok : ∀ k, (h k).val - s.effect.pops k + (s.effect.pushed k).length ≤ P then
    if target = .sim s.label s.var (updatedHeight tm h s.effect hok) then
      .conj (windowGuard tm h w) (updatedRegisterGuard tm h s.effect)
    else falseGuard
  else if target = .reject then
    .conj (windowGuard tm h w) keepAll
  else falseGuard

def simulationGuard {P : ℕ} (l : tm.Λ) (v : tm.σ)
    (h : ∀ k : tm.K, Fin (P + 1)) (target : Control tm P) :
    Guard (R tm P) (G tm) :=
  any (Finset.univ.toList.map fun w : Windows tm (Window.depth (tm.m l)) h =>
    simulationCaseGuard tm l v h target w)

theorem cfgSpace_haltList (x : List (tm.Γ tm.k₁)) :
    cfgSpace tm (haltList tm x) = x.length := by
  unfold cfgSpace haltList
  rw [@Finset.sum_eq_single _ _ _ (@Finset.univ tm.K tm.kFin) _ tm.k₁]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (@Finset.mem_univ _ tm.kFin tm.k₁) h

theorem bound_pos (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)
    (p : Polynomial ℕ) (yes : List Bool → Prop)
    (hdec : DecidesInSpace tm eIn eOut p (fun _ => True) yes) (x : List Bool) :
    0 < p.eval x.length := by
  obtain ⟨b, -, hout⟩ := (hdec x trivial).1
  obtain ⟨t, ht, -⟩ := run_of_outputs tm (x.map eIn.symm) [eOut.symm b] hout.some
  have hs := (hdec x trivial).2 t (haltList tm [eOut.symm b]) ht
  rw [cfgSpace_haltList, List.length_singleton] at hs
  omega

def haltedCondition {P : ℕ} (eOut : tm.Γ tm.k₁ ≃ Bool)
    (h : ∀ k : tm.K, Fin (P + 1)) : Guard (R tm P) (G tm) :=
  if hh : (h tm.k₁).val = 1 then
    let j : Fin P := ⟨0, by have := (h tm.k₁).isLt; omega⟩
    .equal (.old (registerIndex tm tm.k₁ j))
      (.constant (symbolCode tm tm.k₁ (eOut.symm true)))
  else falseGuard

def haltedGuard {P : ℕ} (eOut : tm.Γ tm.k₁ ≃ Bool)
    (h : ∀ k : tm.K, Fin (P + 1)) (target : Control tm P) : Guard (R tm P) (G tm) :=
  if target = .accept then .conj (haltedCondition tm eOut h) keepAll
  else if target = .reject then .conj (.neg (haltedCondition tm eOut h)) keepAll
  else falseGuard

def transitionGuard (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)
    (P : ℕ) (x : List Bool) (hn : x.length ≤ P)
    (source target : Control tm P) : Guard (R tm P) (G tm) :=
  match source with
  | .start =>
      if target = .sim (some tm.main) tm.initialState (initialHeight tm P x.length hn) then
        startGuard tm eIn P x
      else falseGuard
  | .accept => if target = .accept then keepAll else falseGuard
  | .reject => if target = .reject then keepAll else falseGuard
  | .sim (some l) v h => simulationGuard tm l v h target
  | .sim none _ h => haltedGuard tm eOut h target

def reducedAutomaton (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)
    (P : ℕ) (x : List Bool) (hn : x.length ≤ P) : Automaton 1 (Q tm P) (R tm P) (G tm) where
  initial := controlEquiv tm P .start
  final q := decide ((controlEquiv tm P).symm q ≠ .reject)
  guard s _ t := transitionGuard tm eIn eOut P x hn
    ((controlEquiv tm P).symm s) ((controlEquiv tm P).symm t)

def red (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)
    (p : Polynomial ℕ) (yes : List Bool → Prop)
    (hdec : DecidesInSpace tm eIn eOut p (fun _ => True) yes) (x : List Bool) : IntegerInput :=
  let P := p.eval x.length
  let hn := input_length_le_bound tm eIn eOut p yes hdec x
  { alphabetSize := 1
    controlSize := Q tm P
    registerCount := R tm P
    namedConstantCount := G tm
    alphabet_nonempty := by omega
    constants := constants tm
    zeroName := zeroCode tm
    zeroName_value := rfl
    automaton := reducedAutomaton tm eIn eOut P x hn }

end

end RegisterAutomata.PSpace.Hard.Automaton
