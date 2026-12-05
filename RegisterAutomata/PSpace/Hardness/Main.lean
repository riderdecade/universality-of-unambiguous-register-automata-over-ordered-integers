import RegisterAutomata.PSpace.Hardness.Transducer
import RegisterAutomata.PSpace.Basic

/-! PSPACE-hardness of universality for unambiguous register automata. -/

namespace RegisterAutomata.PSpace

open Turing

/-- Every language in PSPACE reduces in polynomial time to the promise problem. -/
theorem pspaceHard : PSPACEHard Promise Yes := by
  rintro L ⟨tm, eIn, eOut, p, hfinite, hdec⟩
  letI := Hard.Automaton.alphabetFintypes tm hfinite
  refine ⟨Hard.Bits.redBits tm eIn eOut p L hdec,
    Hard.Encoder.redBits_polyTime tm eIn eOut p L hdec, fun x => ?_⟩
  rw [Hard.Bits.redBits_eq_encode]
  have h := promise_yes_iff (Hard.Automaton.red tm eIn eOut p L hdec x)
    (Hard.Correct.red_unambiguous tm eIn eOut p L hdec x)
  exact ⟨h.1, h.2.trans (Hard.Correct.red_universal_iff tm eIn eOut p L hdec x)⟩

end RegisterAutomata.PSpace
