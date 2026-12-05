# A direct decidability proof (TCS-0136)

Date: 2026-11-28

Status: complete mathematical proof for the exact model in [problem.md](problem.md). This
document does not claim historical priority or certify that no equivalent
argument was previously known.

## Theorem

Universality is decidable, under the semantic unambiguity promise, for finite
register automata over `(Z,<,=)` with:

- an arbitrary finite nonempty tag alphabet;
- arbitrarily many finite controls and registers;
- all registers initially equal to zero;
- finitely many named integer constants;
- arbitrary quantifier-free Boolean combinations of equality and strict order
  atoms involving the current input, old registers, proposed new registers and
  constants; and
- arbitrary guessed new register values satisfying those guards.

Runs are complete control-and-register-valuation traces. Thus two different
guessed valuations give different runs even when the control sequence is the
same. The empty word is included.

## 1. The core domain

Let `A` be an input automaton satisfying the integer unambiguity promise. Pick
an effectively computable integer `R >= 0` such that every named constant lies
in the interval `[-R,R]`; for example, take the sum of their absolute values.
Put

```
C = {-R,-R+1,...,R}
D = {x in Q : x < -R} union C union {x in Q : R < x}.
```

Interpret the same relational transition formulas over `D`, with all register
guesses ranging over `D`. Denote this interpretation by `A_D`. Every integer is
an element of `D`, but the closed interval `[-R,R]` contains no noninteger
points of `D`.

Only equality and order are used below. No map is required to preserve
successor, distance, addition or any other arithmetic relation.

## 2. Two order-geometric facts

### Fact 1: simultaneous integralization of a finite carrier

For every finite set `S subset D`, there is an increasing automorphism
`e : D -> D` which fixes every point of `C` and sends every member of `S` to an
integer.

Indeed, choose a positive integer `N` divisible by every denominator occurring
in `S`. Define

```
e(x) = -R + N(x+R),  if x < -R;
e(x) = x,             if x in C;
e(x) =  R + N(x-R),  if R < x.
```

This is a strictly increasing bijection of `D`. Its inverse divides the
distance from the appropriate endpoint by `N` and fixes `C`. In particular,

```
p = e^{-1} restricted to Z
```

is a globally defined increasing embedding `Z -> D` fixing `C`. It can be
applied to integer guesses which were not known when `e` was chosen.

### Fact 2: a tail point can be moved while a finite anchor set is fixed

Let `F subset D` be finite and contain `C`. If `x` lies in either rational tail
and `x notin F`, there is an increasing automorphism of `D` which fixes `F`
pointwise and moves `x`.

Choose rational endpoints around `x` in the same tail, avoiding `F`, and use a
nonidentity rational piecewise-affine increasing bijection on that interval,
extended by the identity elsewhere.

Both facts preserve and reflect every atomic equality and strict-order test.
Induction on the Boolean syntax therefore shows that they preserve every guard
of `A`.

## 3. Transfer of semantic unambiguity

**Lemma 1.** If `A` is unambiguous over `Z`, then `A_D` is unambiguous.

Suppose two distinct accepting traces of `A_D` existed on the same word `w`.
Let `S` contain:

- every datum of `w`;
- every register value in both complete traces;
- all named constants; and
- the initial value zero.

Apply one common automorphism `e` from Fact 1 to this entire finite carrier.
The two transported traces are accepting integer traces on the same integer
word `e(w)`. They remain distinct because `e` is injective. This contradicts
integer unambiguity.

Using one common map is essential: separately chosen maps would not guarantee
that the two transported runs read the same word.

## 4. Whole-word anchoring

**Lemma 2.** In every accepting trace of an unambiguous `A_D`, every register
value belongs to `C` or occurs somewhere in the complete input word.

Let `x` be a register value outside those anchors. By Fact 2, choose an
automorphism of `D` fixing the entire word and `C` pointwise but moving `x`.
Transport the complete trace. The resulting trace is accepting on exactly the
same word, but is distinct from the original trace. This contradicts
unambiguity.

The anchor set is the complete word, not merely the already-read prefix.
Therefore the lemma permits a guessed value which equals a future input datum.
It does not replace guessing by causal copying.

This argument is also a concrete instance of the published nominal-set support
principle that equivariant maps do not increase support (Bojanczyk--Klin--Lasota,
Lemma 4.8). The direct moving-point proof above makes the exact trace semantics
and the finite core explicit.

## 5. Universality transfer

**Lemma 3.** Integer universality implies `D`-universality, without using
unambiguity.

Fix an arbitrary finite `D`-word `w`. Choose `e` from Fact 1 for the data values
of `w`. Integer universality gives an accepting integer trace on `e(w)`.
That trace may contain arbitrary additional integer guesses. Apply the global
embedding `p=e^{-1}|Z` to the whole trace. It fixes constants and zero, preserves
all guards and sends `e(w)` back to `w`. Hence `A_D` accepts `w`.

**Lemma 4.** If `A_D` is unambiguous and universal, then `A` is universal over
the integers.

Regard an arbitrary integer word `w` as a `D`-word. By `D`-universality it has
an accepting `D`-trace. Lemma 2 says that every register value in that trace is
in `C` or occurs in `w`. All those values are integers, so the very same trace
is an accepting integer trace.

Combining Lemmas 1, 3 and 4, on the supplied integer-unambiguity promise,

```
A is universal over Z  iff  A_D is universal over D,
```

and `A_D` is unambiguous.

The argument includes the empty word, zero registers, repeated values and
repeated constants. It never counts syntactically duplicated guard clauses as
separate runs.

## 6. Effective reduction to rational ordered atoms

Define the quantifier-free rational predicate

```
P_D(x) := (x < -R) OR (R < x) OR
          (x = -R) OR (x = -R+1) OR ... OR (x = R).
```

The finite construction may be exponentially large in the binary encoding of
`R`; the selected question asks decidability, not a polynomial-time bound.

Construct two automata over `(Q,<,=)`.

1. `B` has the controls and work registers of `A`. Replace every source guard
   `g` by

   ```
   g AND P_D(input) AND P_D(new_1) AND ... AND P_D(new_k).
   ```

   Initial registers contain zero, which belongs to `D`. Hence, by induction,
   every reached old register valuation also lies in `D`. On a `D`-word, the
   complete traces of `B` are literally the complete traces of `A_D`; a word
   containing a datum outside `D` has no accepting `B`-trace.

2. `C_D` has one accepting control, no registers, and a loop guarded by
   `P_D(input)` for each finite tag. It deterministically recognizes exactly
   the rational words whose data all lie in `D`, including the empty word.

By Lemma 1, `B` is unambiguous on every rational word; `C_D` is deterministic.
Moreover,

```
L(B) = L(C_D)  iff  A_D is universal over D
                 iff  A is universal over Z.
```

The state space of `B` may be represented as the full orbit-finite set
`Q_control x Q^k`. The transition relation, initialization and final predicate
are supported by the finite set of rational constants in `C`. The restriction
to `D` is imposed by the finitely supported transition formula; `D` is not
incorrectly treated as an equivariant subset of rational atoms. All finite
order-type presentations required by the register-automaton algorithm are
effectively computable.

## 7. Decision algorithm

Bojanczyk--Fijalkow--Klin--Moerman, Theorem 8.1, decides equivalence of
unambiguous register automata over ordered rational atoms and explicitly permits
arbitrary guessing. Its first footnote states that the theorem also works for
finitely supported automata; the next footnote states that the proof works for
general orbit-finite automata.

Apply that algorithm to `B` and `C_D`. Return `universal` exactly when they are
equivalent. The equivalence above proves total correctness for every input
satisfying the unambiguity promise.

This is a genuine symbolic decision proof, not a claim based on testing finitely
many words or automata.

## 8. Lean correspondence and verification boundary

The domain-transfer portion is formalized by the following declarations in the
`RegisterAutomata` Lean library, folder `Reduction/`:

- `finite_pattern_embedding` and `finite_pattern_automorphism`;
- `dense_tail_automorphism`;
- `core_unambiguous_of_integer`;
- `core_acceptingTrace_anchored`;
- `integer_universal_implies_core_universal`;
- `core_universal_implies_integer`; and
- `IntegerInput.universality_core_equivalence`.

The complete encoded decision endpoint is also formalized; see the
[README](../README.md) for the theorem names and how to check them.

The published rational equivalence theorem is used as an external mathematical
theorem; its forty-page linear-algebra proof is not reimplemented in Lean here.
The project additionally contains a fully formalized internal dense backend and
an executable integer decision route, so the decidability conclusion does not
depend solely on this shortest black-box presentation.

## References

1. M. Bojanczyk, B. Klin, S. Lasota, *Automata Theory in Nominal Sets*, LMCS
   10(3:4), 2014. <https://arxiv.org/abs/1402.0897>
2. M. Bojanczyk, J. Fijalkow, B. Klin, J. Moerman, *Orbit-Finite-Dimensional
   Vector Spaces and Weighted Register Automata*, TheoretiCS 2024, Theorem 8.1.
   <https://arxiv.org/abs/2104.02438>
3. W. Czerwinski, A. Mottet, K. Quaas, *New Techniques for Universality in
   Unambiguous Register Automata*, ICALP 2021.
   <https://doi.org/10.4230/LIPIcs.ICALP.2021.129>
4. K. Quaas, *Universality of Register Automata over Ordered Domains*, in
   Dagstuhl Seminar 21452 report, Section 5.9.
   <https://doi.org/10.4230/DagRep.11.10.57>
