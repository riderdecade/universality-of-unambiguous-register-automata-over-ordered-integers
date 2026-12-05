import RegisterAutomata.Wire.Decidability
import RegisterAutomata.Compact.CompactWireDecisionComputable
import RegisterAutomata.Bottom.BottomWireDecision
import RegisterAutomata.PSpace.Membership.Main
import RegisterAutomata.PSpace.Hardness.Main

/-! The two headline statements about universality of unambiguous register
automata over the integers with order, constants and guessing. -/

namespace RegisterAutomata.PSpace

/-- The universality problem is PSPACE-complete. -/
theorem universality_pspaceComplete : UniversalityPSPACEComplete :=
  ⟨Mem.inPSPACE, pspaceHard⟩

/-- One Turing machine with finite alphabets decides universality on the binary
description of every unambiguous automaton. -/
theorem universality_decidable_by_tm : UniversalityDecidableByTM := by
  obtain ⟨tm, eIn, eOut, p, hfinite, hdec⟩ := Mem.inPSPACE
  refine ⟨tm, eIn, eOut, hfinite, fun I hunambiguous => ?_⟩
  obtain ⟨hpromise, hyes⟩ := promise_yes_iff I hunambiguous
  obtain ⟨b, hb, hrun⟩ := (hdec _ hpromise).1
  exact ⟨b, hb.trans hyes, hrun⟩

end RegisterAutomata.PSpace
