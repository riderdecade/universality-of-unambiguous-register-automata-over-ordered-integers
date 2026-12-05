# Contributing

## Useful tasks

1. Review [`RegisterAutomata/Statement/`](RegisterAutomata/Statement/) and
   [docs/problem.md](docs/problem.md) against the literature.
2. Compare [`Atlas/AtlasDefs.lean`](RegisterAutomata/Atlas/AtlasDefs.lean) with
   the original files of the TCS500 atlas (see [docs/benchmark.md](docs/benchmark.md)).
3. Write a pen-and-paper version of the complexity proof.
4. Settle the complexity of the variant whose registers start empty.
5. Settle PSPACE-hardness for automata without guessing.
6. Report whether `scripts/verify.sh` works on your system.

## Rules

- No `sorry`, no new axioms, no `native_decide`.
- Run `scripts/verify.sh` before proposing a change.
- A change in `RegisterAutomata/Statement/` changes what is claimed. Propose it
  separately and explain why.
- Keep claims in the documentation to what Lean checks. Mark written but
  unformalized arguments as such.

Contributions are accepted under the Apache License 2.0, as in [LICENSE](LICENSE).
