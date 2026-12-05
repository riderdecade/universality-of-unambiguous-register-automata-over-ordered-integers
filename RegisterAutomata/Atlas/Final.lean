import RegisterAutomata.Atlas.AtlasDefs
import RegisterAutomata.Atlas.AtlasSim
import RegisterAutomata.Atlas.TmChain
import RegisterAutomata.Atlas.Decoder

/-- The atlas statement `AtlasA.TCS0136` for universality of unambiguous register
automata over the ordered integers, proved. -/
theorem RegisterAutomata.Atlas.atlas_tcs0136 : AtlasA.TCS0136 := by
  obtain ⟨g, hg, hcorrect⟩ := atlas_decider_computable
  obtain ⟨T⟩ := tm0Computes_of_computable g hg
  obtain ⟨A, hdet, hrun⟩ := atlas_of_tm0 g T
  refine ⟨A, hdet, fun a n k R ha hunamb => ?_⟩
  obtain ⟨t, r, hexec, hyes⟩ := hrun R.code
  exact ⟨t, r, hexec, by rw [hyes]; exact hcorrect a n k R ha hunamb⟩
