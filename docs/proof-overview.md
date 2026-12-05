# How the proofs work

Names are relative to the namespace `RegisterAutomata`; folders are under
[`RegisterAutomata/`](../RegisterAutomata/).

## 1. From the integers to a dense order with a finite core

Order and equality cannot tell the integers apart from a suitable subset of the
rationals: the constants stay inside a fixed finite block of integers, and the
two unbounded tails may be made dense. For unambiguous automata, universality
over one is equivalent to universality over the other
(`IntegerInput.universality_core_equivalence`, folder `Reduction/`). A key step:
in an accepting run of an unambiguous automaton over the dense domain, every
register value is a constant or occurs somewhere in the input word
(`core_acceptingTrace_anchored`).

A prefix protocol then removes the constants, giving an automaton without them
over a dense order.

## 2. A bound on the length of a counterexample

Over a dense order, the runs of an unambiguous automaton are counted by a linear
representation on an orbit-finite-dimensional space. Chains of invariant
subspaces in such spaces have bounded length (`LinearAlgebra/`), which gives an
explicit bound on the length of a shortest rejected word (`Dense/`). This yields a
primitive recursive decision function (`WireAutomaton.universality_decidability`).

## 3. Membership in PSPACE

A compact construction (`Compact/`) keeps all dimensions at most exponential.
Universality becomes the vanishing of a non-negative integer defined from powers
of an exponentially large matrix. It is tested modulo a range of moduli with
polynomially many bits, computing matrix entries by repeated squaring, so
polynomial space suffices (`Arithmetic/`,
`CompactWire.modularDecisionChecked_correct`).

To turn this into a Turing machine statement, `PSpace/` contains:

- `Machine/`: structured programs compiled to Mathlib's `FinTM2`;
- `Lang/`: a small first-order language, its semantics, and a verified compiler
  with time and space bounds (`PSpace.Lang.inPSPACE_of_al`,
  `PSpace.Lang.polyTime_of_al`);
- `Membership/`: the decision procedure written in that language, proved to
  compute the right answer in polynomial space (`PSpace.Mem.inPSPACE`).

## 4. PSPACE-hardness

For a machine running in polynomial space, `PSpace/Hardness/` builds an automaton
whose registers hold the contents of the machine's stacks and which reads one
letter per machine step. It is unambiguous
(`PSpace.Hard.Correct.red_unambiguous`), it is universal exactly when the input
belongs to the language (`PSpace.Hard.Correct.red_universal_iff`), and its
description is computed in polynomial time
(`PSpace.Hard.Encoder.redBits_polyTime`).

## 5. The statement in the TCS500 atlas

The atlas states decidability for its own Turing machine model and its own input
code. It is proved in `Atlas/`: a decoder from the atlas code to the description
used here (computable), Mathlib's translation of partial recursive functions to
single-tape machines, and a simulation of those machines on the atlas's model.
See [benchmark.md](benchmark.md).

## A shorter route to decidability on paper

[decidability-proof.md](decidability-proof.md) proves decidability in a few pages
by combining step 1 with the published equivalence theorem for unambiguous
register automata over ordered rational atoms.
