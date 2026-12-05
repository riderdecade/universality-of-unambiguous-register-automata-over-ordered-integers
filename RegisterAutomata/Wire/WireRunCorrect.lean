import RegisterAutomata.Wire.WireAutomaton

namespace RegisterAutomata.WireAutomaton

theorem mem_pairs (states : List Cfg) (s t : Cfg) :
    (s,t) ∈ pairs states ↔ s ∈ states ∧ t ∈ states := by
  simp [pairs]

theorem mem_edges (p : Parameters) (x : Letter) (states : List Cfg) (n m : Nat) :
    (n,m) ∈ edges (p,x,states) ↔
      ∃ s ∈ states, ∃ t ∈ states,
        Encodable.encode s = n ∧ Encodable.encode t = m ∧ enabled (p,x,s,t) = true := by
  simp only [edges, List.mem_flatMap]
  constructor
  · rintro ⟨⟨s,t⟩, hst, he⟩
    obtain ⟨hs, ht⟩ := (mem_pairs states s t).mp hst
    by_cases h : enabled (p,x,s,t) = true
    · have hh : Encodable.encode s = n ∧ Encodable.encode t = m := by
        simpa [oneEdge, h, eq_comm] using he
      exact ⟨s, hs, t, ht, hh.1, hh.2, h⟩
    · simp [oneEdge, h] at he
  · rintro ⟨s, hs, t, ht, rfl, rfl, h⟩
    exact ⟨(s,t), (mem_pairs states s t).mpr ⟨hs,ht⟩, by simp [oneEdge,h]⟩

theorem mem_finalCodes (final : List Bool) (states : List Cfg) (n : Nat) :
    n ∈ finalCodes final states ↔
      ∃ s ∈ states, Encodable.encode s = n ∧ final[s.1]?.getD false = true := by
  simp only [finalCodes, List.mem_flatMap]
  constructor
  · rintro ⟨s, hs, hn⟩
    by_cases h : final[s.1]?.getD false = true
    · exact ⟨s,hs,by simpa [h,eq_comm] using hn,h⟩
    · simp [h] at hn
  · rintro ⟨s,hs,rfl,h⟩
    exact ⟨s,hs,by simp [h]⟩

def search (p : Parameters) (final : List Bool) (states : List Cfg) :
    Cfg → List Letter → Bool
  | s, [] => final[s.1]?.getD false
  | s, x :: word => states.any fun t =>
      enabled (p,x,s,t) && search p final states t word

theorem travel_nil (s t : Nat) : WireReachability.Travel [] s t ↔ s = t := by
  constructor
  · intro h; cases h; rfl
  · intro h; subst t; exact .nil s

theorem travel_cons (edges : WireReachability.Edges)
    (layers : List WireReachability.Edges) (s t : Nat) :
    WireReachability.Travel (edges::layers) s t ↔
      ∃ u, (s,u) ∈ edges ∧ WireReachability.Travel layers u t := by
  constructor
  · intro h; cases h with
    | cons he hr => exact ⟨_,he,hr⟩
  · rintro ⟨u,he,hr⟩; exact .cons he hr

theorem search_paths (p : Parameters) (final : List Bool) (states : List Cfg)
    (word : List Letter) (s : Cfg) (hs : s ∈ states) :
    search p final states s word = true ↔
      ∃ t ∈ states, final[t.1]?.getD false = true ∧
        WireReachability.Travel (word.map fun x => edges (p,x,states))
          (Encodable.encode s) (Encodable.encode t) := by
  induction word generalizing s with
  | nil =>
    constructor
    · intro hf; exact ⟨s,hs,hf,.nil _⟩
    · rintro ⟨t,ht,hf,hr⟩
      have he : Encodable.encode s = Encodable.encode t := (travel_nil _ _).mp hr
      have heq := Encodable.encode_injective he
      subst t
      exact hf
  | cons x word ih =>
    simp only [search, List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨u,hu,he,hrest⟩
      obtain ⟨t,ht,hf,hr⟩ := (ih u hu).mp hrest
      refine ⟨t,ht,hf,.cons ?_ hr⟩
      exact (mem_edges p x states _ _).mpr ⟨s,hs,u,hu,rfl,rfl,he⟩
    · rintro ⟨t,ht,hf,hr⟩
      obtain ⟨n,he,hr⟩ := (travel_cons _ _ _ _).mp hr
      obtain ⟨v,hv,u,hu,hvenc,huenc,hen⟩ := (mem_edges p x states _ _).mp he
      have heq : v = s := Encodable.encode_injective hvenc
      subst v
      rw [← huenc] at hr
      exact ⟨u,hu,hen,(ih u hu).mpr ⟨t,ht,hf,hr⟩⟩

/-- The concrete forward graph program equals exhaustive guarded run search,
    uniformly for every finite state pool containing the initial state. -/
theorem runCheck_eq_search (p : Parameters) (final : List Bool) (states : List Cfg)
    (initial : Cfg) (hi : initial ∈ states) (word : List Letter) :
    runCheck (p,final,initial,states,word) = search p final states initial word := by
  apply Bool.eq_iff_iff.mpr
  rw [runCheck, WireReachability.accepts_correct, search_paths p final states word initial hi]
  constructor
  · rintro ⟨n,hn,hr⟩
    obtain ⟨t,ht,he,hf⟩ := (mem_finalCodes final states n).mp hn
    rw [← he] at hr
    exact ⟨t,ht,hf,hr⟩
  · rintro ⟨t,ht,hf,hr⟩
    exact ⟨Encodable.encode t, (mem_finalCodes final states _).mpr ⟨t,ht,rfl,hf⟩,hr⟩

end RegisterAutomata.WireAutomaton
