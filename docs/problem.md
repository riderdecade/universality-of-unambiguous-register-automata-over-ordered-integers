# The problem and the conventions fixed here

## Source

Karin Quaas, *Universality of register automata over ordered domains*, Section
5.9 of the report of Dagstuhl Seminar 21452, *Unambiguity in Automata Theory*
(<https://doi.org/10.4230/DagRep.11.10.57>, CC BY 4.0):

> Is the universality problem for unambiguous register automata over the
> integers with order and constants decidable? If yes, what is the complexity?

It is catalogued as
[TCS-0136](https://vaclavrozhon.github.io/atlas/index.html?q=Universality+of+unambiguous+register+automata+over+ordered+integers) in the
TCS500 atlas.

## Conventions

The two sentences leave several points open. They are fixed as follows; the Lean
names are in the namespace `RegisterAutomata`, in
[`Statement/`](../RegisterAutomata/Statement/).

| Point | Choice | Lean |
| --- | --- | --- |
| Words | finite words over $\Sigma \times \mathbb{Z}$, $\Sigma$ finite and nonempty, empty word included | `Letter` |
| Constants | finitely many named integers, one of them naming 0 | `IntegerInput` |
| Guards | built from `true`, `=`, `<`, negation and conjunction over the input, old registers, new registers and constants | `Term`, `Guard` |
| Transitions | one guard for each (state, letter, state); no $\varepsilon$-moves | `Automaton`, `Step` |
| Guessing | the new register values are any values satisfying the guard | `Step` |
| Initial registers | all 0 | `IntegerInput.Unambiguous`, `IntegerInput.Universal` |
| Run | the sequence of (state, register values) | `Run`, `AcceptingTrace` |
| Unambiguity | at most one accepting run per word; runs that differ only in guessed values are different | `Unambiguous` |
| Universality | every word has an accepting run | `Universal` |

## Input encoding

An input `I : IntegerInput` is described by the bit string
`IntegerBinary.encode (WireAutomaton.integerWire I)`, consisting of:

1. the list of named constants, each as a sign bit and a magnitude;
2. the size of the alphabet;
3. the number of states, the number of registers and the initial state;
4. one accepting flag per state;
5. the guard table: for every state, letter and target state, the guard as a
   postfix program, a list of triples `(opcode, slot, slot)`.

A natural number is written as its bit length in unary, a `0`, and its bits. So
constants and the number of registers are written succinctly, while the
transition table lists every (state, letter, state) entry.

That two inputs have the same description exactly when they have the same data is
`WireAutomaton.integerWire_eq_iff`; that the bit string can be decoded is
`IntegerBinary.decode_encode`.

## What the complexity statement means

See [`Statement/Complexity.lean`](../RegisterAutomata/Statement/Complexity.lean).

- **Promise problem.** The promised inputs are the descriptions of unambiguous
  automata (`PSpace.Promise`); the yes-instances are the descriptions of
  unambiguous universal automata (`PSpace.Yes`). Unambiguity is not tested.
- **Machines.** Mathlib's `Turing.FinTM2`, with the extra requirement that every
  stack alphabet is finite.
- **Membership** (`PSpace.InPSPACE`). One machine and one polynomial `p` such that
  on every promised input `x` the machine halts with the correct answer, and every
  configuration of the run holds at most `p(|x|)` symbols on all stacks together,
  input included.
- **Hardness** (`PSpace.PSPACEHard`). For every language `L` in PSPACE in the same
  sense there is a polynomial-time computable `f` such that `f(x)` is always a
  promised input and is a yes-instance exactly when `x ∈ L`.
- **Decidability** (`PSpace.UniversalityDecidableByTM`). One machine that halts
  with the correct answer on the description of every unambiguous automaton.

## Variants

- **Registers start empty** (a special value `⊥`, equal to itself and unordered
  in this formalization): decidability is proved
  (`BottomWire.bottom_universality_primrec`). Complexity is not established here.
- **Without guessing:** such automata are a special case, so the decision
  procedure and the PSPACE upper bound cover them. The lower bound is proved for
  the model with guessing only.
