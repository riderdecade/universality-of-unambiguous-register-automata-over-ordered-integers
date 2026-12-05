# Comparison with the TCS500 atlas entry TCS-0136

- Entry: <https://vaclavrozhon.github.io/atlas/index.html?q=Universality+of+unambiguous+register+automata+over+ordered+integers>
- Atlas repository: <https://github.com/vaclavrozhon/atlas>
- The atlas's Lean statement, `AtlasA.TCS0136`:
  [`Atlas500/GroupA/Trees.lean`, line 107](https://github.com/vaclavrozhon/atlas/blob/ef13e623eee2c6fdc4e65c769774b02d034de743/Atlas500/GroupA/Trees.lean#L107)
  (commit `ef13e62`), with its machine model in
  [`Computation.lean`](https://github.com/vaclavrozhon/atlas/blob/ef13e623eee2c6fdc4e65c769774b02d034de743/Atlas500/GroupA/Computation.lean)

This comparison was made by reading those files on 2026-12-05.

## Written definitions

The entry's definitions and the ones used here agree: a finite nonempty alphabet,
any number of registers starting at 0, integer constants including 0, guards
built from `=` and `<` with negation and conjunction, guessed new values, runs as
state and register sequences, unambiguity as at most one accepting run per word,
and the empty word included.

The entry's acceptance criterion asks for a Lean-checked proof of decidability in
this promised class (or of undecidability). It names tight complexity as a further
question.

## Lean statements

| | `AtlasA.TCS0136` | `PSpace.UniversalityDecidableByTM` |
| --- | --- | --- |
| Machine | the atlas's own Turing machine (`AtlasA.TM`) | Mathlib's `Turing.FinTM2`, finite alphabets |
| Input bits | `AtlasA.RegAut.code` | `IntegerBinary.encode (integerWire I)` |
| Constants | integers written inside guards | a list of named constants referred to by index |
| Registers, guards, runs, unambiguity, universality | the same notions | the same notions |

## Status of the link

**`AtlasA.TCS0136` is not proved in this repository.** The two statements are
expected to be equivalent, but a formal proof needs:

1. a computable translation from the atlas's input code to the one used here,
   collecting the constants that occur in guards;
2. a simulation of `Turing.FinTM2` machines by `AtlasA.TM` machines;
3. the statement `AtlasA.TCS0136` itself, derived from the two points above.

The atlas statements are developed with a different Lean version (4.30.0) than
this repository (4.32.0). Contributions towards this link are welcome.
