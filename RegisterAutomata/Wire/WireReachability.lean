import RegisterAutomata.Computability.PostfixComputable

namespace RegisterAutomata.WireReachability

abbrev Edges := List (Nat × Nat)

def has (n : Nat) (xs : List Nat) : Bool :=
  xs.foldr (fun x b => decide (x = n) || b) false

theorem has_eq_true (n : Nat) (xs : List Nat) : has n xs = true ↔ n ∈ xs := by
  induction xs with
  | nil => simp [has]
  | cons x xs ih =>
    change (decide (x = n) || has n xs) = true ↔ n ∈ x :: xs
    simp only [Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

theorem has_primrec : Primrec₂ has := by
  have hstep : Primrec₂ (fun (p : Nat × List Nat) (s : Nat × Bool) =>
      decide (s.1 = p.1) || s.2) :=
    ((Primrec.dom_bool₂ Bool.or).comp
      ((Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp Primrec.fst)).decide)
      (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.list_foldr Primrec.snd (Primrec.const false) hstep

def advance (reachable : List Nat) (edges : Edges) : List Nat :=
  edges.flatMap fun e => bif has e.1 reachable then [e.2] else []

theorem mem_advance (reachable : List Nat) (edges : Edges) (t : Nat) :
    t ∈ advance reachable edges ↔ ∃ s ∈ reachable, (s,t) ∈ edges := by
  simp only [advance, List.mem_flatMap]
  constructor
  · rintro ⟨⟨s,u⟩, he, ht⟩
    by_cases h : has s reachable = true
    · simp [h] at ht
      subst u
      exact ⟨s, (has_eq_true s reachable).mp h, he⟩
    · simp [h] at ht
  · rintro ⟨s, hs, he⟩
    refine ⟨(s,t), he, ?_⟩
    simp [(has_eq_true s reachable).mpr hs]

theorem advance_primrec : Primrec₂ advance := by
  have hstep : Primrec₂ (fun (p : List Nat × Edges) (e : Nat × Nat) =>
      bif has e.1 p.1 then [e.2] else []) := by
    apply Primrec.cond
      (has_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
    · exact Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [])
    · exact Primrec.const []
  exact Primrec.list_flatMap Primrec.snd hstep

def run (layers : List Edges) (reachable : List Nat) : List Nat :=
  layers.foldl advance reachable

inductive Travel : List Edges → Nat → Nat → Prop
  | nil (s : Nat) : Travel [] s s
  | cons {edges layers s u t} : (s,u) ∈ edges → Travel layers u t →
      Travel (edges :: layers) s t

/-- All paths through all finite layers, with no fixed size or enumeration limit. -/
theorem mem_run (layers : List Edges) (reachable : List Nat) (t : Nat) :
    t ∈ run layers reachable ↔ ∃ s ∈ reachable, Travel layers s t := by
  induction layers generalizing reachable with
  | nil =>
    constructor
    · intro ht; exact ⟨t, ht, .nil t⟩
    · rintro ⟨s, hs, ht⟩; cases ht; exact hs
  | cons edges layers ih =>
    change t ∈ run layers (advance reachable edges) ↔ _
    rw [ih]
    constructor
    · rintro ⟨u, hu, ht⟩
      obtain ⟨s, hs, hsu⟩ := (mem_advance reachable edges u).mp hu
      exact ⟨s, hs, .cons hsu ht⟩
    · rintro ⟨s, hs, ht⟩
      cases ht with
      | @cons _ _ _ u _ he hr =>
        exact ⟨u, (mem_advance reachable edges u).mpr ⟨s, hs, he⟩, hr⟩

theorem run_primrec : Primrec₂ run := by
  have hstep : Primrec₂ (fun (_ : List Edges × List Nat) (p : List Nat × Edges) =>
      advance p.1 p.2) := advance_primrec.comp
        (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldl Primrec.fst Primrec.snd hstep

def accepts (layers : List Edges) (initial : Nat) (final : List Nat) : Bool :=
  final.foldr (fun t b => has t (run layers [initial]) || b) false

abbrev Args := List Edges × Nat × List Nat

theorem accepts_primrec : Primrec (fun p : Args => accepts p.1 p.2.1 p.2.2) := by
  have hr : Primrec (fun p : Args => run p.1 [p.2.1]) :=
    run_primrec.comp Primrec.fst
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const []))
  have hstep : Primrec₂ (fun (p : Args) (s : Nat × Bool) =>
      has s.1 (run p.1 [p.2.1]) || s.2) :=
    ((Primrec.dom_bool₂ Bool.or).comp
      (has_primrec.comp (Primrec.fst.comp Primrec.snd) (hr.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.list_foldr (Primrec.snd.comp Primrec.snd) (Primrec.const false) hstep

theorem accepts_computable : Computable (fun p : Args => accepts p.1 p.2.1 p.2.2) :=
  accepts_primrec.to_comp

theorem accepts_correct (layers : List Edges) (initial : Nat) (final : List Nat) :
    accepts layers initial final = true ↔ ∃ t ∈ final, Travel layers initial t := by
  induction final with
  | nil => simp [accepts]
  | cons t final ih =>
    change (has t (run layers [initial]) || accepts layers initial final) = true ↔ _
    simp only [Bool.or_eq_true, ih,
      has_eq_true, mem_run, List.mem_singleton, exists_eq_left]
    simp only [List.mem_cons, or_and_right, exists_or,
      exists_eq_left]

end RegisterAutomata.WireReachability
