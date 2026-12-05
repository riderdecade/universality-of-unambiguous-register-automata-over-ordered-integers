import RegisterAutomata.Compact.CompactEncoding

namespace RegisterAutomata.Compact
attribute [local instance] Dense.valueLT

def sourceConstants {s c : Nat} (spec : Prefix.CoreSpec s c) (l : Int) : Fin c → Data l s :=
  fun j => corePoint l (spec.constantAnchor j)

def sourceInitial {s c : Nat} (spec : Prefix.CoreSpec s c) (l : Int) : Data l s :=
  corePoint l spec.zeroAnchor

theorem step_encode_iff {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (l : Int) (anchor : Rat)
    (u v : Configuration (Data l s) q k) (x : Letter (Data l s) a) :
    Step (compactCompile spec A) Dense.noConstants
      (encodeConfiguration spec.positive l anchor u)
      (mapLetter some (encodeLetter spec.positive l anchor x))
      (encodeConfiguration spec.positive l anchor v) ↔
    Step A (sourceConstants spec l) u x v := by
  simp only [Step, encodeConfiguration, encodeLetter, mapLetter, compactCompile,
    stateData_simState, letterData_taggedLetter]
  rw [simulationGuard_normalized spec.positive l anchor]
  simp only [(codeEquiv spec.positive l anchor x.2).property,
    (codeEquiv spec.positive l anchor (u.2 _)).property,
    (codeEquiv spec.positive l anchor (v.2 _)).property, code_value,
    implies_true, true_and]
  exact (step_map_iff A Subtype.val Subtype.val_injective (fun _ _ => Iff.rfl)
    (sourceConstants spec l) u v x)

theorem step_anchor {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (l : Int) (anchor : Rat)
    (u : Configuration (Data l s) q k)
    (v : Configuration Dense.Value (simCount q k s+1) (k+1))
    (x : Letter Rat (inputCount a s+1))
    (h : Step (compactCompile spec A) Dense.noConstants
      (encodeConfiguration spec.positive l anchor u) (mapLetter some x) v) :
    v.2 0 = some anchor := by
  rcases step_cases spec A _ _ _ _ _ _ h with hp | ht
  · simp at hp
  · obtain ⟨os,idata,ns,_,_,_,hg⟩ := ht
    exact (simulationGuard_parts spec.constantAnchor idata.2 os.2 ns.2
      (A.guard os.1 idata.1 ns.1) x.2 _ _).mp hg |>.1

theorem step_target_decode {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (l : Int) (anchor : Rat)
    (u : Configuration (Data l s) q k)
    (v : Configuration Dense.Value (simCount q k s+1) (k+1))
    (x : Letter (Data l s) a)
    (h : Step (compactCompile spec A) Dense.noConstants
      (encodeConfiguration spec.positive l anchor u)
      (mapLetter some (encodeLetter spec.positive l anchor x)) v) :
    ∃ t : Configuration (Data l s) q k,
      v = encodeConfiguration spec.positive l anchor t ∧ Step A (sourceConstants spec l) u x t := by
  obtain ⟨t,ht⟩ := good_at_anchor spec.positive l anchor v
    (step_target_good spec A _ _ _ h) (step_anchor spec A l anchor u v _ h)
  refine ⟨t,ht,?_⟩
  rw [ht] at h
  exact (step_encode_iff spec A l anchor u t x).mp h

theorem run_encode {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (l : Int) (anchor : Rat)
    {u v : Configuration (Data l s) q k} {w : List (Letter (Data l s) a)}
    {tr : List (Configuration (Data l s) q k)}
    (h : Run A (sourceConstants spec l) u w tr v) :
    Run (compactCompile spec A) Dense.noConstants (encodeConfiguration spec.positive l anchor u)
      (Dense.inputWord (w.map (encodeLetter spec.positive l anchor)))
      (tr.map (encodeConfiguration spec.positive l anchor)) (encodeConfiguration spec.positive l anchor v) := by
  induction h with
  | nil => exact .nil _
  | cons hs hr ih =>
      exact .cons ((step_encode_iff spec A l anchor _ _ _).mpr hs) ih

theorem run_decode {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (l : Int) (anchor : Rat)
    (u : Configuration (Data l s) q k) (w : List (Letter (Data l s) a))
    (tr : List (Configuration Dense.Value (simCount q k s+1) (k+1)))
    (v : Configuration Dense.Value (simCount q k s+1) (k+1))
    (h : Run (compactCompile spec A) Dense.noConstants (encodeConfiguration spec.positive l anchor u)
      (Dense.inputWord (w.map (encodeLetter spec.positive l anchor))) tr v) :
    ∃ tr' v', Run A (sourceConstants spec l) u w tr' v' ∧
      tr = tr'.map (encodeConfiguration spec.positive l anchor) ∧
      v = encodeConfiguration spec.positive l anchor v' := by
  induction w generalizing u tr v with
  | nil => cases h; exact ⟨[],u,.nil _,rfl,rfl⟩
  | cons x w ih =>
      cases h with
      | @cons _ t _ _ _ ts hs hr =>
          obtain ⟨t',ht,hst⟩ := step_target_decode spec A l anchor u t x hs
          rw [ht] at hr
          obtain ⟨ts',v',hrr,htr,hv⟩ := ih t' ts v hr
          exact ⟨t'::ts',v',.cons hst hrr,by simp only [ht,htr,List.map_cons],hv⟩

theorem initial_encode {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (l : Int) (anchor : Rat) :
    encodeConfiguration spec.positive l anchor (A.initial,fun _ : Fin k => sourceInitial spec l) =
      (simState (A.initial,fun _ => .core spec.zeroAnchor),fun _ => some anchor) := by
  simp only [encodeConfiguration,sourceInitial,code_corePoint]
  apply Prod.ext
  · rfl
  · funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem prefix_target_iff {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (l : Int) (anchor : Rat)
    (old : Fin (k+1) → Dense.Value)
    (v : Configuration Dense.Value (simCount q k s+1) (k+1)) :
    Step (compactCompile spec A) Dense.noConstants (0,old) (0,some anchor) v ↔
      v = encodeConfiguration spec.positive l anchor (A.initial,fun _ => sourceInitial spec l) := by
  constructor
  · intro h
    rcases step_cases spec A 0 v.1 0 anchor old v.2 h with hp | ht
    · obtain ⟨_,_,hd,hv⟩ := hp
      rw [initial_encode]
      exact Prod.ext (stateData_some v.1 _ hd) hv
    · obtain ⟨os,_,_,hp,_⟩ := ht
      simp at hp
  · intro h
    rw [h,initial_encode]
    exact (prefix_step spec A anchor old _).mpr rfl

@[simp] theorem final_encode {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (l : Int) (anchor : Rat) (v : Configuration (Data l s) q k) :
    (compactCompile spec A).final (encodeConfiguration spec.positive l anchor v).1 = A.final v.1 := by
  simp [encodeConfiguration,compactCompile]

noncomputable def fullWord {a c s : Nat} (spec : Prefix.CoreSpec s c) (l : Int) (anchor : Rat)
    (w : List (Letter (Data l s) a)) : List (Letter Rat (inputCount a s+1)) :=
  (0,anchor) :: w.map (encodeLetter spec.positive l anchor)

noncomputable def fullTrace {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (l : Int) (anchor : Rat)
    (tr : List (Configuration (Data l s) q k)) :
    List (Configuration Dense.Value (simCount q k s+1) (k+1)) :=
  encodeConfiguration spec.positive l anchor (A.initial,fun _ => sourceInitial spec l) ::
    tr.map (encodeConfiguration spec.positive l anchor)

theorem accepting_trace_iff {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (l : Int) (anchor : Rat) (w : List (Letter (Data l s) a))
    (tr : List (Configuration Dense.Value (simCount q k s+1) (k+1))) :
    Dense.AcceptingTrace (compactCompile spec A) (fullWord spec l anchor w) tr ↔
      ∃ tr', AcceptingTrace A (sourceConstants spec l) (sourceInitial spec l) w tr' ∧
        tr = fullTrace spec A l anchor tr' := by
  constructor
  · rintro ⟨last,hr,hf⟩
    cases hr with
    | @cons _ t _ _ _ ts hp hr =>
        have ht := (prefix_target_iff spec A l anchor _ t).mp hp
        rw [ht] at hr
        obtain ⟨ts',last',hs,htr,hl⟩ := run_decode spec A l anchor _ w ts last hr
        refine ⟨ts',⟨last',hs,?_⟩,?_⟩
        · simpa only [hl,final_encode] using hf
        · simp only [fullTrace,ht,htr]
  · rintro ⟨tr',⟨last,hr,hf⟩,rfl⟩
    refine ⟨encodeConfiguration spec.positive l anchor last,?_,?_⟩
    · exact .cons ((prefix_target_iff spec A l anchor _ _).mpr rfl)
        (run_encode spec A l anchor hr)
    · simpa only [final_encode] using hf

theorem fullTrace_injective {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (l : Int) (anchor : Rat) :
    Function.Injective (fullTrace spec A l anchor) := by
  intro x y h
  apply List.map_injective_iff.mpr (encodeConfiguration_injective spec.positive l anchor)
  exact (List.cons.inj h).2

/-- Bijection of complete accepting trace lists, not merely languages. -/
noncomputable def acceptingTraceEquiv {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (l : Int) (anchor : Rat) (w : List (Letter (Data l s) a)) :
    {tr // AcceptingTrace A (sourceConstants spec l) (sourceInitial spec l) w tr} ≃
    {tr // Dense.AcceptingTrace (compactCompile spec A) (fullWord spec l anchor w) tr} :=
  Equiv.ofBijective
    (fun tr => ⟨fullTrace spec A l anchor tr.val,
      (accepting_trace_iff spec A l anchor w _).mpr ⟨tr.val,tr.property,rfl⟩⟩)
    ⟨by
      intro x y h
      exact Subtype.ext (fullTrace_injective spec A l anchor (congrArg Subtype.val h)), by
      intro tr
      obtain ⟨ts,hs,ht⟩ := (accepting_trace_iff spec A l anchor w tr.val).mp tr.property
      exact ⟨⟨ts,hs⟩,Subtype.ext ht.symm⟩⟩

theorem accepts_fullWord_iff {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (l : Int) (anchor : Rat) (w : List (Letter (Data l s) a)) :
    Dense.Accepts (compactCompile spec A) (fullWord spec l anchor w) ↔
      Accepts A (sourceConstants spec l) (sourceInitial spec l) w := by
  constructor
  · rintro ⟨tr,ht⟩
    obtain ⟨ts,hs,_⟩ := (accepting_trace_iff spec A l anchor w tr).mp ht
    exact ⟨ts,hs⟩
  · rintro ⟨tr,ht⟩
    exact ⟨fullTrace spec A l anchor tr,
      (accepting_trace_iff spec A l anchor w _).mpr ⟨tr,ht,rfl⟩⟩

end RegisterAutomata.Compact
