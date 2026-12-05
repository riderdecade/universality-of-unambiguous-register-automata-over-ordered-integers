import RegisterAutomata.Compact.CompactTrace

namespace RegisterAutomata.Compact
attribute [local instance] Dense.valueLT

theorem letterData_some {a s : Nat} (x : Fin (inputCount a s+1)) (d : InputData a s)
    (h : letterData x = some d) : x = taggedLetter d := by
  revert h
  refine Fin.cases ?_ (fun j => ?_) x
  · intro h; simp at h
  · intro h
    change some (((inputCodec a s).symm j).1,tagOfNumber (((inputCodec a s).symm j).2)) = some d at h
    rw [← Option.some.inj h]
    unfold taggedLetter
    congr 1
    have he : tagNumber (tagOfNumber (((inputCodec a s).symm j).2)) =
        ((inputCodec a s).symm j).2 := (tagEquiv s).right_inv _
    rw [he]
    exact ((inputCodec a s).apply_symm_apply j).symm

theorem letterData_none {a s : Nat} (x : Fin (inputCount a s+1))
    (h : @letterData a s x = none) : x = 0 := by
  revert h
  refine Fin.cases (fun _ => rfl) (fun j => ?_) x
  intro h
  simp [letterData] at h

theorem step_decode_word {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (l : Int) (anchor : Rat)
    (u : Configuration (Data l s) q k)
    (v : Configuration Dense.Value (simCount q k s+1) (k+1))
    (x : Letter Rat (inputCount a s+1))
    (h : Step (compactCompile spec A) Dense.noConstants
      (encodeConfiguration spec.positive l anchor u) (mapLetter some x) v) :
    ∃ y : Letter (Data l s) a, ∃ t : Configuration (Data l s) q k,
      x = encodeLetter spec.positive l anchor y ∧
      v = encodeConfiguration spec.positive l anchor t ∧ Step A (sourceConstants spec l) u y t := by
  rcases step_cases spec A _ _ _ _ _ _ h with hp | ht
  · simp at hp
  · obtain ⟨os,idata,ns,_,hx,_,hg⟩ := ht
    have hi := ((simulationGuard_parts spec.constantAnchor idata.2 os.2 ns.2
      (A.guard os.1 idata.1 ns.1) x.2 _ _).mp hg).2.1
    obtain ⟨b,hb,hc⟩ := (inputCondition_eval idata.2 x.2 _ _).mp hi
    have hba : anchor = b := Option.some.inj hb
    subst b
    let y : Letter (Data l s) a := (idata.1,decode l anchor ⟨(idata.2,x.2),hc⟩)
    have hy : x = encodeLetter spec.positive l anchor y := by
      simp only [encodeLetter,y,code_decode]
      exact Prod.ext (letterData_some x.1 idata hx) rfl
    rw [hy] at h
    obtain ⟨t,ht,hst⟩ := step_target_decode spec A l anchor u v y h
    exact ⟨y,t,hy,ht,hst⟩

theorem run_decode_word {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (l : Int) (anchor : Rat)
    (u : Configuration (Data l s) q k) (w : List (Letter Rat (inputCount a s+1)))
    (tr : List (Configuration Dense.Value (simCount q k s+1) (k+1)))
    (v : Configuration Dense.Value (simCount q k s+1) (k+1))
    (h : Run (compactCompile spec A) Dense.noConstants (encodeConfiguration spec.positive l anchor u)
      (Dense.inputWord w) tr v) :
    ∃ w' tr' v', w = w'.map (encodeLetter spec.positive l anchor) ∧
      Run A (sourceConstants spec l) u w' tr' v' ∧
      tr = tr'.map (encodeConfiguration spec.positive l anchor) ∧
      v = encodeConfiguration spec.positive l anchor v' := by
  induction w generalizing u tr v with
  | nil => cases h; exact ⟨[],[],u,rfl,.nil _,rfl,rfl⟩
  | cons x w ih =>
      cases h with
      | @cons _ t _ _ _ ts hs hr =>
          obtain ⟨x',t',hx,ht,hst⟩ := step_decode_word spec A l anchor u t x hs
          rw [ht] at hr
          obtain ⟨w',ts',v',hw,hrr,htr,hv⟩ := ih t' ts v hr
          exact ⟨x'::w',t'::ts',v',by simp only [List.map_cons,hx,hw],
            .cons hst hrr,by simp only [List.map_cons,ht,htr],hv⟩

/-- Every accepted word, with arbitrary guessed trace, is a genuine encoded
word. The anchor is extracted from its first real input, not assumed. -/
theorem accepting_word_decode {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (l : Int)
    (w : List (Letter Rat (inputCount a s+1)))
    (tr : List (Configuration Dense.Value (simCount q k s+1) (k+1)))
    (h : Dense.AcceptingTrace (compactCompile spec A) w tr) :
    ∃ anchor : Rat, ∃ w' tr', w = fullWord spec l anchor w' ∧
      AcceptingTrace A (sourceConstants spec l) (sourceInitial spec l) w' tr' ∧
      tr = fullTrace spec A l anchor tr' := by
  cases w with
  | nil => exact (no_empty_acceptance spec A ⟨tr,h⟩).elim
  | cons x w =>
      obtain ⟨last,hr,hf⟩ := h
      cases hr with
      | @cons _ t _ _ _ ts hp hr =>
          have hx : x.1 = 0 := by
            rcases step_cases spec A _ _ _ _ _ _ hp with hp | ht
            · exact letterData_none x.1 hp.2.1
            · obtain ⟨os,_,_,hh,_⟩ := ht
              change (none : Option (SimData q k s)) = some os at hh
              cases hh
          have he : x = (0,x.2) := Prod.ext hx rfl
          change Step (compactCompile spec A) Dense.noConstants (0,fun _ => none)
            (x.1,some x.2) t at hp
          rw [hx] at hp
          have ht := (prefix_target_iff spec A l x.2 _ t).mp hp
          rw [ht] at hr
          obtain ⟨w',ts',last',hw,hs,htr,hl⟩ := run_decode_word spec A l x.2 _ w ts last hr
          refine ⟨x.2,w',ts',?_,⟨last',hs,?_⟩,?_⟩
          · exact congrArg₂ List.cons he hw
          · simpa only [hl,final_encode] using hf
          · simp only [fullTrace,ht,htr]

theorem compiled_unambiguous {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (l : Int)
    (hu : Unambiguous A (sourceConstants spec l) (sourceInitial spec l)) :
    Dense.Unambiguous (compactCompile spec A) := by
  intro w tr₁ tr₂ h₁ h₂
  obtain ⟨anchor,w',ts₁,hw,hs₁,ht₁⟩ := accepting_word_decode spec A l w tr₁ h₁
  rw [hw] at h₂
  obtain ⟨ts₂,hs₂,ht₂⟩ := (accepting_trace_iff spec A l anchor w' tr₂).mp h₂
  rw [ht₁,ht₂,hu w' ts₁ ts₂ hs₁ hs₂]

end RegisterAutomata.Compact
