import Lean.Util.CollectAxioms
import Lean.Elab.Command
import RegisterAutomata

/-!
Checks that the main theorems prove the stated propositions and use no axioms
beyond the three standard ones. Run with

    lake env lean scripts/CheckTheorems.lean

Any error makes the command fail.
-/

open Lean Elab Command RegisterAutomata

/-! ### The headline theorems have exactly the types in `Statement/Complexity.lean` -/

example : PSpace.UniversalityPSPACEComplete := PSpace.universality_pspaceComplete

example : PSpace.UniversalityDecidableByTM := PSpace.universality_decidable_by_tm

/-- The statement of TCS-0136 in the TCS500 atlas (see `Atlas/AtlasDefs.lean`). -/
example : AtlasA.TCS0136 := Atlas.atlas_tcs0136

/-! ### Axioms -/

def mainTheorems : List Name :=
  [``RegisterAutomata.PSpace.universality_pspaceComplete,
   ``RegisterAutomata.PSpace.universality_decidable_by_tm,
   ``RegisterAutomata.PSpace.Mem.inPSPACE,
   ``RegisterAutomata.PSpace.pspaceHard,
   ``RegisterAutomata.WireAutomaton.universality_decidability,
   ``RegisterAutomata.CompactWire.compact_integer_universality_primrec,
   ``RegisterAutomata.BottomWire.bottom_universality_primrec,
   ``RegisterAutomata.Atlas.atlas_tcs0136,
   ``RegisterAutomata.Example.lastDatum_unambiguous,
   ``RegisterAutomata.Example.lastDatum_universal]

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

run_cmd do
  for n in mainTheorems do
    let axs ← liftCoreM (collectAxioms n)
    for a in axs do
      unless standardAxioms.contains a do
        throwError "{n} depends on the non-standard axiom {a}"
    IO.println s!"OK  {n}  axioms: {axs.toList}"
  IO.println "ALL_THEOREMS_USE_ONLY_STANDARD_AXIOMS"
