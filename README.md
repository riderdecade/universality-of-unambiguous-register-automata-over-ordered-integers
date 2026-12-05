# Universality of unambiguous register automata over the ordered integers

**Problem TCS-0136** of the TCS500 benchmark · asked by Karin Quaas at Dagstuhl
Seminar 21452 · formalized in Lean 4 with Mathlib

[中文说明](README.zh-CN.md)

| Link | Where it goes |
| --- | --- |
| **This problem on the web** | [TCS-0136 · Universality of unambiguous register automata over ordered integers](https://vaclavrozhon.github.io/atlas/index.html?q=Universality+of+unambiguous+register+automata+over+ordered+integers) |
| **TCS500 GitHub repository** | [github.com/vaclavrozhon/atlas](https://github.com/vaclavrozhon/atlas) |
| TCS500 Lean statements | [branch `codex/tcs500-lean`](https://github.com/vaclavrozhon/atlas/tree/codex/tcs500-lean) · [index of all 500 problems](https://github.com/vaclavrozhon/atlas/blob/codex/tcs500-lean/Atlas500/INDEX.md) |
| This problem's Lean statement there | [`AtlasA.TCS0136` in `Atlas500/GroupA/Trees.lean`](https://github.com/vaclavrozhon/atlas/blob/ef13e623eee2c6fdc4e65c769774b02d034de743/Atlas500/GroupA/Trees.lean#L107) |

> **The question.** *Is the universality problem for unambiguous register
> automata over the integers with order and constants decidable? If yes, what is
> the complexity?*
> — Karin Quaas, [Report of Dagstuhl Seminar 21452](https://doi.org/10.4230/DagRep.11.10.57),
> Section 5.9 (CC BY 4.0)

| | Answer proved here | Lean theorem |
| --- | --- | --- |
| Decidable? | **Yes** | [`universality_decidable_by_tm`](RegisterAutomata/Results.lean) |
| Complexity? | **PSPACE-complete** | [`universality_pspaceComplete`](RegisterAutomata/Results.lean) |

> [!IMPORTANT]
> **What is checked, and what is not.**
>
> - **Checked by computer:** the proofs are correct for the definitions in
>   [`Statement/`](RegisterAutomata/Statement/). Lean verifies this mechanically.
> - **Not checked by anyone yet:** that those definitions really mean the question
>   Quaas asked. No human expert has reviewed them. If a definition is subtly
>   off, the theorems would answer a slightly different question.
> - **Connected to the TCS500 Lean version:** the TCS500 site has its own Lean
>   statement of this problem, with a different machine model and input format.
>   It is proved here too (`RegisterAutomata.Atlas.atlas_tcs0136`), using copies
>   of their definitions. Whether their statement says what the problem means is
>   again a question for human review.
>   See [docs/benchmark.md](docs/benchmark.md).
> - **No claim to be first:** we have not searched the literature to establish
>   priority.

## The problem

### In words

A *register automaton* reads a word whose letters carry integers. It has finitely
many states and finitely many registers, each holding an integer. On each letter
it moves to a new state and new register values, subject to a test that may only
**compare** numbers (`=`, `<`). It may **guess** the new register values.

It is *unambiguous* if no word has two different accepting runs, and *universal*
if it accepts every word. The question: given an automaton that is promised to be
unambiguous, can an algorithm tell whether it is universal, and at what cost?

### Precisely

| Object | Definition |
| --- | --- |
| Data word | a finite sequence $(a_1,x_1)\cdots(a_n,x_n)$ with $a_i \in \Sigma$ (finite, nonempty) and $x_i \in \mathbb{Z}$; the empty word is included |
| Automaton | states $Q$, initial state $q_0$, accepting states $F \subseteq Q$, registers $r_1,\dots,r_k$ ($k \ge 0$), integer constants $c_1,\dots,c_m$ (one of them is 0), and a guard $\varphi_{p,a,q}$ for all $p,q \in Q$, $a \in \Sigma$ |
| Guard | $\varphi ::= \mathrm{true} \mid u = v \mid u < v \mid \neg\varphi \mid \varphi \wedge \varphi$, where $u,v$ are the input $x$, an old register $r_i$, a new register $r_i'$ or a constant $c_j$ |
| Step | $(p,\bar r) \xrightarrow{(a,x)} (q,\bar r')$ whenever $\varphi_{p,a,q}(x,\bar r,\bar r',\bar c)$ holds in $\mathbb{Z}$; any $\bar r'$ satisfying the guard is allowed |
| Run | a sequence of configurations $(\text{state},\text{registers})$ starting at $(q_0,0,\dots,0)$, one step per letter; *accepting* if it ends in $F$ |
| Unambiguous | every data word has **at most one** accepting run, counting guessed values |
| Universal | every data word has **at least one** accepting run |

**Decision problem.** *Input:* a binary description of an unambiguous automaton
(unambiguity is promised, not checked). *Output:* whether it is universal.

### An example

One register. The automaton guesses the number the word will end with.

```mermaid
stateDiagram-v2
    direction LR
    [*] --> s0
    s0 --> s1 : guess r (any value)
    s0 --> s2 : new r = x
    s1 --> s1 : new r = r
    s1 --> s2 : x = r, new r = r
    s0 --> [*]
    s2 --> [*]
```

States `s0` and `s2` accept, and `s2` has no outgoing transition. For a word of
length at least 2 there are infinitely many possible guesses, but only the guess
equal to the last number survives. So every word has exactly one accepting run:
the automaton is unambiguous and universal. Lean checks both claims in
[`RegisterAutomata/Example.lean`](RegisterAutomata/Example.lean).

## Verify it yourself

You need [elan](https://github.com/leanprover/elan) (it installs the pinned Lean
version automatically), `git`, `bash`, and about 10 GB of free disk space.

```sh
git clone <this repository> register-automata
cd register-automata
scripts/verify.sh
```

The script downloads prebuilt Mathlib, then

1. checks that the sources contain no `sorry`, new axiom or `native_decide`;
2. builds every module;
3. checks the statements of the main theorems and that they use only the
   standard axioms `propext`, `Classical.choice` and `Quot.sound`;
4. replays the proofs in the Lean kernel, starting from an empty environment.

It ends with `VERIFICATION PASSED`. Expect the build to take a while (tens of
minutes on a desktop machine).

Without `bash`, run the same steps 2–4 directly:

```sh
lake exe cache get
lake build
lake env lean scripts/CheckTheorems.lean
lake env lean scripts/KernelReplay.lean
```

## What you need to read to trust the result

Lean checks the proofs. What it cannot check is that the statements say what you
think they say. Everything needed for that is in
[`RegisterAutomata/Statement/`](RegisterAutomata/Statement/), which imports only
Mathlib:

| File | Contents |
| --- | --- |
| [`Automaton.lean`](RegisterAutomata/Statement/Automaton.lean) | guards, automata, runs, unambiguity, universality |
| [`Input.lean`](RegisterAutomata/Statement/Input.lean) | automata over $\mathbb{Z}$ with constants, registers starting at 0 |
| [`BinaryCodec.lean`](RegisterAutomata/Statement/BinaryCodec.lean) | binary code for numbers and lists |
| [`Encoding.lean`](RegisterAutomata/Statement/Encoding.lean) | the bit string that describes an automaton |
| [`Complexity.lean`](RegisterAutomata/Statement/Complexity.lean) | PSPACE, PSPACE-hardness and the two theorem statements |

The complexity notions are defined for Mathlib's multi-stack Turing machines
(`Turing.FinTM2`) with finite alphabets; space is the total length of all stacks,
input included; hardness is under polynomial-time many-one reductions. Details:
[docs/problem.md](docs/problem.md).

## All main theorems

Names are in the namespace `RegisterAutomata`.

| Theorem | What it says | File |
| --- | --- | --- |
| `PSpace.universality_pspaceComplete` | the problem is PSPACE-complete | [Results](RegisterAutomata/Results.lean) |
| `PSpace.universality_decidable_by_tm` | one Turing machine decides it from binary descriptions | [Results](RegisterAutomata/Results.lean) |
| `PSpace.Mem.inPSPACE` | membership in PSPACE | [Membership/Main](RegisterAutomata/PSpace/Membership/Main.lean) |
| `PSpace.pspaceHard` | PSPACE-hardness | [Hardness/Main](RegisterAutomata/PSpace/Hardness/Main.lean) |
| `WireAutomaton.universality_decidability` | a primitive recursive decision function | [Wire/Decidability](RegisterAutomata/Wire/Decidability.lean) |
| `CompactWire.compact_integer_universality_primrec` | the same, by the construction used for the space bound | [Compact/CompactWireDecisionComputable](RegisterAutomata/Compact/CompactWireDecisionComputable.lean) |
| `BottomWire.bottom_universality_primrec` | decidable also when registers start empty | [Bottom/BottomWireDecision](RegisterAutomata/Bottom/BottomWireDecision.lean) |
| `Atlas.atlas_tcs0136` | the TCS500 atlas's own Lean statement `AtlasA.TCS0136` | [Atlas/Final](RegisterAutomata/Atlas/Final.lean) |

How the proofs work: [docs/proof-overview.md](docs/proof-overview.md). A
pen-and-paper decidability proof: [docs/decidability-proof.md](docs/decidability-proof.md).

## Relation to the TCS500 entry

| | Atlas entry [TCS-0136](https://vaclavrozhon.github.io/atlas/index.html?q=Universality+of+unambiguous+register+automata+over+ordered+integers) | This repository |
| --- | --- | --- |
| Model | finite alphabet, any number of registers starting at 0, guards over `=` and `<`, constants, guessing, unambiguity on full runs | the same |
| Main target | decidability; a tight complexity bound is a further question | decidability **and** PSPACE-completeness |
| Lean statement | [`AtlasA.TCS0136`](https://github.com/vaclavrozhon/atlas/blob/ef13e623eee2c6fdc4e65c769774b02d034de743/Atlas500/GroupA/Trees.lean#L107), with its own machine model and input code | proved as `Atlas.atlas_tcs0136`; the main statements above use Mathlib's machines |

The written definitions agree, and the atlas's own Lean statement is proved in
this repository: the atlas's definitions are copied unchanged into
[`Atlas/AtlasDefs.lean`](RegisterAutomata/Atlas/AtlasDefs.lean), and
`scripts/verify.sh` checks that `AtlasA.TCS0136` follows. How this is done:
[docs/benchmark.md](docs/benchmark.md).

## What is not established

- Expert review of definitions and proofs.
- Priority over earlier literature.
- The complexity of the variant whose registers start empty (only decidability).
- PSPACE-hardness for automata without guessing (the upper bound covers them).

## Repository layout

```text
RegisterAutomata/
  Statement/       definitions and theorem statements (read this)
  Results.lean     the two headline theorems
  Example.lean     the example above
  Model/           facts about runs and guards
  Reduction/       from the integers to a form with a finite set of constants
  LinearAlgebra/   length bounds from ordered-atom linear algebra
  Dense/           the problem over a dense order and its linear model
  Arithmetic/      matrix powers computed modulo small numbers
  Compact/         the compact construction behind the decision procedure
  Wire/, Encoding/ automata as data and as bit strings
  Computability/   primitive recursiveness certificates
  Bottom/          the variant with initially empty registers
  PSpace/          Turing machines, a small verified programming language,
                   membership (Membership/) and hardness (Hardness/)
  Atlas/           the TCS500 atlas's Lean statement and its proof
scripts/           verification
docs/              problem, proof overview, written proof, atlas comparison
```

## References

- K. Quaas, *Universality of register automata over ordered domains*, in the
  report of Dagstuhl Seminar 21452, Section 5.9. <https://doi.org/10.4230/DagRep.11.10.57>
- W. Czerwiński, A. Mottet, K. Quaas, *New techniques for universality in
  unambiguous register automata*, ICALP 2021. <https://doi.org/10.4230/LIPIcs.ICALP.2021.129>
- M. Bojańczyk, J. Fijalkow, B. Klin, J. Moerman, *Orbit-finite-dimensional
  vector spaces and weighted register automata*, TheoretiCS 2024. <https://arxiv.org/abs/2104.02438>
- M. Bojańczyk, B. Klin, S. Lasota, *Automata theory in nominal sets*, LMCS 2014.
  <https://arxiv.org/abs/1402.0897>

## About

This formalization was developed with AI assistance. Corrections and reviews are
welcome; see [CONTRIBUTING.md](CONTRIBUTING.md). Citation data:
[CITATION.cff](CITATION.cff). License: [Apache 2.0](LICENSE).
