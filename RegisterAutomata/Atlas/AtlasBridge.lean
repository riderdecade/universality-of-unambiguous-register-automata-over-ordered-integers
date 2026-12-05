import RegisterAutomata.Statement.Input
import RegisterAutomata.Atlas.AtlasDefs
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange

/-!
Model-level comparison with the atlas statement of TCS-0136.

`AtlasCopy` reproduces, in a few lines, the definitions of register automata
used by the atlas statement `AtlasA.TCS0136` (guards, `RegAut`, `RegAut.run`).
`AtlasBridge` translates such an automaton into an `IntegerInput` and proves that
unambiguity and universality agree.
-/

namespace AtlasBridge

open AtlasA

/-- The atom semantics used in `RegAut.run`. -/
def atomVal {k : Nat} (z : Int) (o v : Fin k → Int) :
    Option (Bool × RTerm k × RTerm k) → (Nat → Unit) → Prop :=
  fun g _ => match g with
    | none => True
    | some (b, s, t) => if b then s.val z o v < t.val z o v else s.val z o v = t.val z o v

/-! ### Collecting the constants -/

def termConsts {k : Nat} : RTerm k → List Int
  | .z c => [c]
  | _ => []

def atomConsts {k : Nat} : Option (Bool × RTerm k × RTerm k) → List Int
  | none => []
  | some (_, u, v) => termConsts u ++ termConsts v

def gconsts {k : Nat} : Fml (Option (Bool × RTerm k × RTerm k)) → List Int
  | .atom p => atomConsts p
  | .neg f => gconsts f
  | .both f g => gconsts f ++ gconsts g
  | .ex _ f => gconsts f

def allConsts {a n k : Nat} (A : RegAut a n k) : List Int :=
  (List.finRange n).flatMap fun i => (List.finRange a).flatMap fun s =>
    (List.finRange n).flatMap fun j => gconsts (A.table i s j)

theorem mem_allConsts {a n k : Nat} (A : RegAut a n k) (q : Fin n) (x : Fin a) (r : Fin n)
    {c : Int} (h : c ∈ gconsts (A.table q x r)) : c ∈ allConsts A := by
  unfold allConsts
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  exact ⟨q, x, r, h⟩

/-! ### Naming the constants: 0 first, then every constant that occurs -/

def cval (rest : List Int) (j : Fin (rest.length + 1)) : Int := (0 :: rest).getD j 0

def cidx (rest : List Int) (x : Int) : Fin (rest.length + 1) :=
  ⟨min ((0 :: rest).idxOf x) rest.length, by omega⟩

theorem cval_cidx {rest : List Int} {x : Int} (h : x ∈ 0 :: rest) :
    cval rest (cidx rest x) = x := by
  have hlt : (0 :: rest).idxOf x < (0 :: rest).length := List.idxOf_lt_length_iff.mpr h
  have hle : (0 :: rest).idxOf x ≤ rest.length := by
    simp only [List.length_cons] at hlt
    omega
  unfold cval cidx
  simp only [Nat.min_eq_left hle]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  simpa using List.getElem_idxOf hlt

/-! ### Translating guards -/

def trTerm {k : Nat} (rest : List Int) : RTerm k → RegisterAutomata.Term k (rest.length + 1)
  | .datum => .input
  | .old i => .old i
  | .new i => .new i
  | .z c => .constant (cidx rest c)

def trAtom {k : Nat} (rest : List Int) :
    Option (Bool × RTerm k × RTerm k) → RegisterAutomata.Guard k (rest.length + 1)
  | none => .truth
  | some (false, u, v) => .equal (trTerm rest u) (trTerm rest v)
  | some (true, u, v) => .less (trTerm rest u) (trTerm rest v)

def trGuard {k : Nat} (rest : List Int) :
    Fml (Option (Bool × RTerm k × RTerm k)) → RegisterAutomata.Guard k (rest.length + 1)
  | .atom p => trAtom rest p
  | .neg f => .neg (trGuard rest f)
  | .both f g => .conj (trGuard rest f) (trGuard rest g)
  | .ex _ _ => .truth

theorem trTerm_eval {k : Nat} (rest : List Int) (t : RTerm k)
    (h : ∀ c ∈ termConsts t, c ∈ 0 :: rest) (z : Int) (o v : Fin k → Int) :
    (trTerm rest t).eval (cval rest) z o v = t.val z o v := by
  cases t with
  | datum => rfl
  | old i => rfl
  | new i => rfl
  | z c => exact cval_cidx (h c (by simp [termConsts]))

theorem trAtom_eval {k : Nat} (rest : List Int) (p : Option (Bool × RTerm k × RTerm k))
    (h : ∀ c ∈ atomConsts p, c ∈ 0 :: rest) (z : Int) (o v : Fin k → Int) :
    (trAtom rest p).eval (cval rest) z o v ↔ atomVal z o v p (fun _ => ()) := by
  match p with
  | none => exact Iff.rfl
  | some (b, u, w) =>
    have hu : ∀ c ∈ termConsts u, c ∈ 0 :: rest := fun c hc =>
      h c (by simp [atomConsts, hc])
    have hw : ∀ c ∈ termConsts w, c ∈ 0 :: rest := fun c hc =>
      h c (by simp [atomConsts, hc])
    cases b
    · simp only [trAtom, RegisterAutomata.Guard.eval, trTerm_eval rest u hu, trTerm_eval rest w hw,
        atomVal, Bool.false_eq_true, if_false]
    · simp only [trAtom, RegisterAutomata.Guard.eval, trTerm_eval rest u hu, trTerm_eval rest w hw,
        atomVal, if_true]

theorem trGuard_eval {k : Nat} (rest : List Int) (g : Fml (Option (Bool × RTerm k × RTerm k)))
    (hv : g.all (fun _ => True) (fun _ => False))
    (h : ∀ c ∈ gconsts g, c ∈ 0 :: rest) (z : Int) (o v : Fin k → Int) :
    (trGuard rest g).eval (cval rest) z o v ↔ g.eval (atomVal z o v) (fun _ => ()) := by
  induction g with
  | atom p => exact trAtom_eval rest p h z o v
  | neg f ih =>
    simp only [trGuard, RegisterAutomata.Guard.eval, Fml.eval]
    exact not_congr (ih hv h)
  | both f g ihf ihg =>
    simp only [Fml.all] at hv
    have hf : ∀ c ∈ gconsts f, c ∈ 0 :: rest := fun c hc => h c (by simp [gconsts, hc])
    have hg : ∀ c ∈ gconsts g, c ∈ 0 :: rest := fun c hc => h c (by simp [gconsts, hc])
    simp only [trGuard, RegisterAutomata.Guard.eval, Fml.eval]
    exact and_congr (ihf hv.1 hf) (ihg hv.2 hg)
  | ex i f ih => exact absurd hv.1 id

/-! ### From a register automaton to an input of the decision problem -/

def trAut {a n k : Nat} (A : RegAut a n k) :
    RegisterAutomata.Automaton a n k ((allConsts A).length + 1) where
  initial := A.start
  final := A.final
  guard q x r := trGuard (allConsts A) (A.table q x r)

def trInput {a n k : Nat} (A : RegAut a n k) (ha : 0 < a) : RegisterAutomata.IntegerInput where
  alphabetSize := a
  controlSize := n
  registerCount := k
  namedConstantCount := (allConsts A).length + 1
  alphabet_nonempty := ha
  constants := cval (allConsts A)
  zeroName := ⟨0, by omega⟩
  zeroName_value := by simp [cval]
  automaton := trAut A

/-! ### Runs: position functions versus lists of configurations -/

section Runs
open RegisterAutomata

variable {a q k c : Nat}

/-- `p` lists the configurations of a run of `A` from `s` on `w` at every position,
`tr` is the list of the configurations after each step, `last` the final one. -/
def Rel (A : Automaton a q k c) (cs : Fin c → Int) (s : Configuration Int q k)
    (w : List (Letter Int a)) (tr : List (Configuration Int q k))
    (last : Configuration Int q k) (p : Fin (w.length + 1) → Configuration Int q k) : Prop :=
  p 0 = s ∧ p (Fin.last _) = last ∧ tr = List.ofFn (fun i : Fin w.length => p i.succ) ∧
    ∀ i : Fin w.length, Step A cs (p i.castSucc) w[i] (p i.succ)

theorem run_iff (A : Automaton a q k c) (cs : Fin c → Int) :
    ∀ (w : List (Letter Int a)) (s : Configuration Int q k) (tr : List (Configuration Int q k))
      (last : Configuration Int q k),
      Run A cs s w tr last ↔ ∃ p, Rel A cs s w tr last p := by
  intro w
  induction w with
  | nil =>
    intro s tr last
    constructor
    · intro h
      cases h
      exact ⟨fun _ => s, rfl, rfl, rfl, fun i => i.elim0⟩
    · rintro ⟨p, h0, hl, htr, _⟩
      have e : last = s := by rw [← hl]; exact h0
      have : tr = [] := by simpa using htr
      subst e; subst this
      exact Run.nil _
  | cons x w ih =>
    intro s tr last
    constructor
    · intro h
      cases h with
      | @cons _ t _ _ _ tr' hs hr =>
        obtain ⟨p', h0, hl, htr, hst⟩ := (ih t tr' last).mp hr
        refine ⟨Fin.cons s p', rfl, ?_, ?_, ?_⟩
        · show (Fin.cons s p' : Fin (w.length + 1 + 1) → Configuration Int q k)
              (Fin.last (w.length + 1)) = last
          rw [← Fin.succ_last, Fin.cons_succ]
          exact hl
        · show t :: tr' = List.ofFn (fun i : Fin (w.length + 1) =>
            (Fin.cons s p' : Fin (w.length + 1 + 1) → Configuration Int q k) i.succ)
          simp only [Fin.cons_succ]
          rw [List.ofFn_succ, h0, htr]
        · intro i
          refine Fin.cases ?_ ?_ i
          · simpa [h0] using hs
          · intro j
            rw [(Fin.succ_castSucc j).symm]
            simpa [Fin.cons_succ] using hst j
    · rintro ⟨p, h0, hl, htr, hst⟩
      have hs := hst 0
      have e0 : (0 : Fin (w.length + 1)).castSucc = 0 := rfl
      rw [e0, h0] at hs
      rw [List.ofFn_succ] at htr
      subst htr
      refine Run.cons hs ((ih (p (Fin.succ 0)) _ last).mpr ⟨fun j => p j.succ, rfl, ?_, rfl, ?_⟩)
      · show p (Fin.succ (Fin.last w.length)) = last
        rw [Fin.succ_last]
        exact hl
      · intro i
        have := hst i.succ
        rw [(Fin.succ_castSucc i).symm] at this
        exact this

end Runs

/-! ### The atlas semantics of a run, in terms of `Step` -/

theorem atlas_step_iff {a n k : Nat} (A : RegAut a n k)
    (c d : RegisterAutomata.Configuration Int n k) (x : RegisterAutomata.Letter Int a) :
    RegisterAutomata.Step (trAut A) (cval (allConsts A)) c x d ↔
      (A.table c.1 x.1 d.1).eval (atomVal x.2 c.2 d.2) (fun _ => ()) :=
  trGuard_eval (allConsts A) (A.table c.1 x.1 d.1) (A.valid _ _ _)
    (fun cc hc => List.mem_cons_of_mem _ (mem_allConsts A _ _ _ hc)) x.2 c.2 d.2

theorem atlasRun_iff {a n k : Nat} (A : RegAut a n k) (w : List (Fin a × Int))
    (p : Fin (w.length + 1) → Fin n × (Fin k → Int)) :
    A.run w p ↔ (p 0 = (A.start, fun _ => 0) ∧ A.final (p (Fin.last _)).1 = true ∧
      ∀ i : Fin w.length, RegisterAutomata.Step (trAut A) (cval (allConsts A))
        (p i.castSucc) w[i] (p i.succ)) := by
  unfold RegAut.run
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun i => ?_))
  exact (atlas_step_iff A _ _ _).symm

theorem accepts_iff {a n k : Nat} (A : RegAut a n k) (w : List (Fin a × Int)) :
    RegisterAutomata.Accepts (trAut A) (cval (allConsts A)) (0 : Int) w ↔ ∃ p, A.run w p := by
  constructor
  · rintro ⟨tr, last, hr, hf⟩
    obtain ⟨p, h0, hl, _, hst⟩ := (run_iff _ _ w _ tr last).mp hr
    exact ⟨p, (atlasRun_iff A w p).mpr ⟨h0, by rw [hl]; exact hf, hst⟩⟩
  · rintro ⟨p, hp⟩
    obtain ⟨h0, hf, hst⟩ := (atlasRun_iff A w p).mp hp
    exact ⟨_, p (Fin.last _),
      (run_iff _ _ w _ _ _).mpr ⟨p, h0, rfl, rfl, hst⟩, hf⟩

theorem unambiguous_iff {a n k : Nat} (A : RegAut a n k) :
    RegisterAutomata.Unambiguous (trAut A) (cval (allConsts A)) (0 : Int) ↔
      ∀ w p q, A.run w p → A.run w q → p = q := by
  constructor
  · intro h w p q hp hq
    obtain ⟨hp0, hpf, hps⟩ := (atlasRun_iff A w p).mp hp
    obtain ⟨hq0, hqf, hqs⟩ := (atlasRun_iff A w q).mp hq
    have := h w (List.ofFn fun i : Fin w.length => p i.succ)
      (List.ofFn fun i : Fin w.length => q i.succ)
      ⟨p (Fin.last _), (run_iff _ _ w _ _ _).mpr ⟨p, hp0, rfl, rfl, hps⟩, hpf⟩
      ⟨q (Fin.last _), (run_iff _ _ w _ _ _).mpr ⟨q, hq0, rfl, rfl, hqs⟩, hqf⟩
    have hfun := List.ofFn_inj.mp this
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hp0, hq0]
    · exact congrFun hfun j
  · intro h w tr1 tr2 ⟨l1, r1, f1⟩ ⟨l2, r2, f2⟩
    obtain ⟨p, p0, pl, ptr, pst⟩ := (run_iff _ _ w _ tr1 l1).mp r1
    obtain ⟨q, q0, ql, qtr, qst⟩ := (run_iff _ _ w _ tr2 l2).mp r2
    have hp : A.run w p := (atlasRun_iff A w p).mpr ⟨p0, by rw [pl]; exact f1, pst⟩
    have hq : A.run w q := (atlasRun_iff A w q).mpr ⟨q0, by rw [ql]; exact f2, qst⟩
    rw [ptr, qtr, h w p q hp hq]

/-! ### The result -/

theorem unambiguous_iff_input {a n k : Nat} (A : RegAut a n k) (ha : 0 < a) :
    (trInput A ha).Unambiguous ↔ ∀ w p q, A.run w p → A.run w q → p = q :=
  unambiguous_iff A

theorem universal_iff_input {a n k : Nat} (A : RegAut a n k) (ha : 0 < a) :
    (trInput A ha).Universal ↔ ∀ w, ∃ p, A.run w p :=
  forall_congr' fun w => accepts_iff A w

end AtlasBridge
