# A stream from two authorship routes

[Write a transition and a readout](../../../../experiments/expressions/codata/Twin.forms).
Prove one equation at an arbitrary tick. The library then identifies
the entire stream and the list produced for each requested length.
This worked again for an independently chosen exponential recurrence.
Keep both routes for the guarded trial. The project can already express
the new proof, though at a substantial cost in explicit arithmetic.

## Run the experiment

From the project shell at the repository root run

```sh
bash experiments/expressions/codata/replay.sh
```

The script prints a temporary directory. Each project gets an unchanged
[session](session.md) with a checked translation and selected names.
Its answers must match a direct Lean process per request. For each
version we try lengths 0, 1, 2, 3, 6, 17 and 65, missing, negative,
nonnumeric and extra input, then length 4. The ordinary project CLI
also gets length 17. [The driver](../../../../experiments/expressions/codata/check.py)
checks values against an independent formula. Long lists may wrap across
lines. Both routes must agree even on formatting. Parsing, printing,
the translation itself and the host's execution of Lean are trusted.
The proofs below concern the emitted declarations.

For another length, set `out` to the printed directory. Keep the original
providers separate from the generated modules when starting a new session.
For ordinary Lean alone use the following with the built modules.

```sh
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean -j1 -EhasSorry --run Growing.lean 5
' _ "$out"
```

Expect `[(0, 0), (1, 1), (2, 3), (4, 5), (6, 9)]`. The independent Lean
route needs only PairIO, StreamEquations, Changed and Growing with
their integrated imports. It can be built without running the translator.

## Which laws do the work?

For small types, let the author supply a total function `c : S → A × S`.
The first field is observable before the state changes. The head of
`u s` must be the first field and its tail must be `u (c s).2`.
[StreamEquations](../../../../experiments/expressions/codata/StreamEquations.lean)
packages any such map as a coalgebra morphism. Mathlib's `Stream'.corec'`
satisfies both equations. The terminal property of
[function streams](../../../../SquareKit/ProductStreams.lean) identifies
the two morphisms. Comparison into the countable power gives the categorical
unfolding too. Neither product construction runs in the executable.

A state map and a value map must commute with the step on every source
state. Then `corec_transport` transports the whole stream by equality of
all finite prefixes, via [unfold_transport](../../../../Applications/Progress/Streams.lean)
and the [prefix bridge](../../../../Applications/Progress/SpineObservations.lean).
For the clock state n with output `out n` and successor n+1, the author proves

```text
c (state n) = (out n, state (n+1))
```

The shifted output satisfies the clock equations. Uniqueness gives
`at_time`, then `prefix_by_time` checks the executable `Progress.unfold`
from `state 0` against `List.range` mapped by out. This describes finite
output values. Runtime resource bounds and guarded recursion need
additional results.

## The change

Start at (0,0) and observe the pair. For (x,y) ↦ (y,x+1) the answer
at n is (⌊n/2⌋,⌊(n+1)/2⌋). [Lean](../../../../experiments/expressions/codata/Baseline.lean)
and the project both use `Nat.add_div_right` for the clock equation.
[Installed](../../../../experiments/expressions/codata/Installed.lean)
checks the two entries at all lengths and the updates on arbitrary inputs.

After freezing both versions, StreamEquations and PairIO, the incremental
research session supplied (x,y) ↦ (y+1,2x+1) and the following independent
requirement. At tick 2k return (2(p−1),3(p−1)), at 2k+1 return (3p−2,4p−3),
where p = 2^k. Both [Lean](../../../../experiments/expressions/codata/Changed.lean)
and the [changed project](../../../../experiments/expressions/codata/Growth.forms)
instead use a uniform expression. Put a(n) = 2^⌊n/2⌋ − 1 and return

```text
(a(n) + a(n+1), a(n+1) + 2a(n)).
```

Since a(n+2) = 2a(n)+1 this pair satisfies the new equation.
[ChangedCheck](../../../../experiments/expressions/codata/ChangedCheck.lean)
proves its agreement with the requested formulas, including natural
subtraction, and checks both installed transitions on **all** pairs.
The ordinary proof uses `omega` after exposing the powers. The project
uses successor cancellation, positive powers and distributivity, orienting
the product with two on the right to simplify the proof. The library
and IO adapter stayed fixed.

| Source | Lines | Bytes | Imports or bindings | Declarations | Of which proofs |
|---|---:|---:|---:|---:|---:|
| Baseline.lean | 22 | 741 | 2 imports | 11 | 2 |
| Twin.forms | 36 | 1564 | 21 library, 2 use | 12 | 2 |
| Changed.lean | 35 | 1053 | 2 imports | 13 | 3 |
| Growth.forms | 64 | 2885 | 34 library, 2 use | 17 | 5 |

Totals count each definition, abbreviation, proof and entry once.
Imports, provider bindings and launchers are separate. After freezing
the comparison we capitalized the two Lean predicates `Spec` and
their references to follow the naming convention. Counts are unchanged.

The trial used Lean 4.35.0 and the repository project frontend.
Both routes could use existing libraries, the frozen stream equations
and shared IO adapter, local builds and diagnostics. There was no
separate time or token limit. The author model and reasoning settings
were not recorded. Design readers supplied prior examples and a
separate agent supplied the changed task.

These are whole author files. Lean also has two-line launchers.
The projects use six-line selection files. Emitted files have 90 and
128 lines including source bytes in hex, checks and prints. Common setup
cost 93 lines for the stream library and 11 for IO. The separate view
comparison takes 119, the two external probes 110 and 46. Reproduce
with `wc -lc` on the sources and temporary `AuthorFile_*.lean`.
Both projects need provider checks, translation and Lean elaboration.
The direct version needs Lean elaboration. This comparison counts
source and describes checks, without estimating elapsed time.

One implementer wrote both versions, Lean first, after reading a private
delivery-only project prototype. Only the change request was independent.
Lean inferred equal endpoints too early with `apply Prod.ext rfl`.
Using `refine` let the goal guide the projections. The generated state
alias also obstructed a rewrite through a stream type. Composing the two
specialized prefix equalities worked. The initial test harness incorrectly
required long lists to occupy one line. The current parser compares values
independently of wrapping. No host arithmetic theorem specific to this pair
was needed for either entry. The independent checks still use ordinary Lean.

## Recovery boundaries

[StreamViews](../../../../experiments/expressions/codata/StreamViews.lean)
uses the [typed equation language](../../../../SquareKit/EquationTranspose.lean)
on one cons layer holding an actual tail. The two cells are projections.
Transposing twice in the two directions recovers the original columns.
The transposed constructor recovers the stream by eta. A machine supplies
the tail by unfolding its successor. Finite cons syntax alone would still
need a leaf interpretation. Adding a coordinate column retains both
old cells. The new read primitive uses the ordinary cons and coordinate
operations supplied by Lean. Replacing that column with the head projection
also survives transposition, yet fails at tick one. A coherent extension
needs its own law.

For a pure [designated-input consumer](../../symmetric-producer-consumer-assessment.md),
plug the answer at i into k. Equality of these commands is stream equality
since k may be the identity. A family varying over all small result types
comes from a stream exactly when postcomposition on results commutes
with the family. Evaluating at identity recovers the stream. With only
Boolean results, a command can query k at both false and true and conjoin
the answers. Neither choice of one Boolean represents it. This account
does not give control effects or prescribe an evaluation order.

Two policies can still be observationally indistinguishable.

* Increment the opposite component. From zero this swaps the streams
  and preserves every sum but changes the second pair.
* Override states with x greater than y. The initial trajectory never
  visits them. Even every pure command agrees, while (1,0) detects
  the update difference directly.

The [bounded parser control](../../../../experiments/expressions/stream/challenge/Invisible.lean)
likewise changes reset on a token that no accepted word contains.
Its proof uses indexed witnesses. Here the invariant comes from the
trajectory. Require a policy law whenever the transition itself matters.
Neither example justifies recovering internal state from behavior.

The next tests are #1154 for guarded equations, #1155 for delivery
and costs and #1156 for changing the ambient category. A separate
[filtered zip](../../stream-fusion.md) in #1162 tests interruption during
silent work.
