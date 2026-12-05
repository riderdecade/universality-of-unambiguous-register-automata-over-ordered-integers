# The TCS500 atlas entry TCS-0136 and its Lean statement

- Entry: <https://vaclavrozhon.github.io/atlas/index.html?q=Universality+of+unambiguous+register+automata+over+ordered+integers>
- Atlas repository: <https://github.com/vaclavrozhon/atlas>
- The atlas's Lean statement, `AtlasA.TCS0136`:
  [`Atlas500/GroupA/Trees.lean`, line 107](https://github.com/vaclavrozhon/atlas/blob/ef13e623eee2c6fdc4e65c769774b02d034de743/Atlas500/GroupA/Trees.lean#L107)
  (commit `ef13e62`), with its machine model in
  [`Computation.lean`](https://github.com/vaclavrozhon/atlas/blob/ef13e623eee2c6fdc4e65c769774b02d034de743/Atlas500/GroupA/Computation.lean)

## Result

`RegisterAutomata.Atlas.atlas_tcs0136 : AtlasA.TCS0136` is proved in
[`RegisterAutomata/Atlas/Final.lean`](../RegisterAutomata/Atlas/Final.lean). It
uses only the axioms `propext`, `Classical.choice` and `Quot.sound`;
`scripts/verify.sh` checks this and replays the proof in the kernel.

`AtlasA.TCS0136` says: there is a deterministic atlas Turing machine that, on the
atlas's bit-string code of every unambiguous register automaton over the integers
(with a nonempty alphabet), halts and answers whether the automaton is universal.
It has no time or space bound.

## Where the definitions come from

[`Atlas/AtlasDefs.lean`](../RegisterAutomata/Atlas/AtlasDefs.lean) contains the
atlas definitions needed to state the theorem: the machine model, the binary
codes, the guards, `RegAut`, `RegAut.run` and `TCS0136`. They were copied without
change from the files `Computation.lean`, `Logic.lean` and `Trees.lean` of the
commit above, selecting only the lines that the statement depends on. They are
compiled here with Lean 4.32 and the Mathlib version pinned in this repository;
the atlas project itself uses Lean 4.30. We found no top-level licence file on the atlas
branch; please ask its authors before reusing these copied lines elsewhere.

Check the copy against the original if you rely on it.

## The written definitions agree

The entry's definitions and the ones used here agree: a finite nonempty alphabet,
any number of registers starting at 0, integer constants, guards built from `=`
and `<` with negation and conjunction, guessed new values, runs as state and
register sequences, unambiguity as at most one accepting run per word, and the
empty word included. The entry names decidability as the main target and tight
complexity as a further question.

## How the atlas statement is proved

1. **Same automata, same notions.**
   [`Atlas/AtlasBridge.lean`](../RegisterAutomata/Atlas/AtlasBridge.lean) turns an
   atlas automaton into an `IntegerInput` of this repository (the constants that
   occur in guards are collected into the list of named constants, together with
   0) and proves that unambiguity and universality are the same on both sides
   (`unambiguous_iff_input`, `universal_iff_input`).
2. **A computable decider on atlas codes.**
   [`Atlas/Decoder.lean`](../RegisterAutomata/Atlas/Decoder.lean) with
   `DcBasic`, `DcParse`, `DcPrim` reads the atlas code, produces the description
   used in this repository and applies the primitive recursive decision function
   `WireAutomaton.universality_decidability`. The result is a computable
   `g : List Bool → Bool` that is correct on codes of unambiguous automata
   (`atlas_decider_computable`).
3. **Every computable function has an atlas machine.**
   `TmChain` uses Mathlib's translation of partial recursive functions into
   Turing machines (`TM2`, then `TM1`, then single-tape `TM0`) to describe `g` as
   a finite single-tape machine (`tm0Computes_of_computable`, interface in
   `Tm0Spec`). `AtlasSim` with `AtlasSimDefs`, `AtlasSimLoad`, `AtlasSimRun`
   builds from such a machine an atlas machine that loads the input, simulates
   the machine step by step and reads the answer (`atlas_of_tm0`).
4. **Assembly:** `Atlas/Final.lean`.

Since `AtlasA.TCS0136` has no resource bound, this route needs only
computability. The complexity results do not use it.

## What this does not show

That the atlas statement faithfully captures the problem is a question for human
review, as for the statements in
[`Statement/`](../RegisterAutomata/Statement/). The decoder is only claimed to be
correct on codes of automata; on other bit strings it returns an arbitrary
answer, which the atlas statement allows.
