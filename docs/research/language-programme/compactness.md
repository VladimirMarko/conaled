# One trace for a sequence of monitors

[Issue #910](https://github.com/VladimirMarko/conaled/issues/910) separates
two promises a language might offer its authors. A checker can validate
a finite witness for every finite group of tests. Constructing a single
model of all the tests requires another argument. Even for Boolean streams,
that step recovers the problem of finding a path through an infinite binary
tree.

[Temporal.Monitor.Compactness](../../../SquareKit/Temporal/Compactness.lean)
proves both implications in Lean. The [weak arithmetic proposal](monitor.md)
led to a [checked reversal in arbitrary RCA₀ models](subsystem.md).

## What the author supplies

Let F be a sequence of [bounded monitors](../../../SquareKit/Temporal/Monitor.lean).
Test i reads up to and including time `(F i).horizon` starting at zero.
For each m take the maximum of those widths over i less than m, or zero
for m = 0. `FiniteWindows` asks for a word of exactly that length on
which the actual monitor runs all return `.satisfied` for these tests.
Each m may have a different witness. `Common` requires one infinite
Boolean stream satisfying every formula at time zero.

By `finiteWindows_iff`, one may equally supply a separate infinite stream
for each finite group. Pad a word with false bits or take the required
prefix. The monitor's `run_complete` proves agreement in both directions.

## Two reductions

* **From paths.** `testingTree F` accepts a word of length n if it
  passes the first n tests whose windows fit. Short windows for later
  tests and long windows for earlier tests are deferred. A shorter
  prefix can only lose obligations, and each retained verdict agrees
  with the same infinite extension. A witness for the first n formulas
  therefore supplies a node at level n after padding or truncation.
  Test i is enforced by the larger of i+1 and its width. `testingTree_path`
  identifies paths exactly with common traces.
* **To paths.** For a Boolean membership test T, `testsOf T` queries one
  word per index. A member gives a tautology. A missing word gives a
  prohibition against beginning with that word. Code zero denotes the
  empty word. Prepending a bit b changes code c to 2c+1+b, so the first bit
  changes fastest. `word_code` proves no word is missed. This order differs
  from the lexicographic proposal and includes the root. The pattern ends
  with a tautology, so its declared width is one more than the word length.
  A node as deep as the maximum test width supplies a finite witness by
  prefix closure. A common trace has every prefix in T by construction.
  The formulas use just `atom id`, negation, conjunction and next.

The two statements `compactness_iff_paths` and `simpleCompactness_iff_paths`
are conditional comparisons. The [host application](../../../Examples/MonitorCompactness.lean)
separately proves `BinaryPaths` with Mathlib's
`exists_seq_forall_proj_of_forall_finite`. Take the finite set of accepted
words at each length and use truncation as the projection. A compatible
sequence of words determines the trace by its successive last bits.

## What changes the conclusion?

With one fixed bound B on all widths, `common_of_uniform_width` uses only
the finite set of B-bit candidates. If none works, collect a failing index
for each by finite induction. One sufficiently long initial group now
has no possible witness. This proof uses classical contradiction in Lean
and does not assume the path principle.

At the other extreme, test i may require silence at i. Each finite group
is satisfied by a trace that turns true immediately after those positions.
The entire family forces permanent silence. Adding a single **unbounded**
requirement that a true bit eventually occurs destroys compactness.
`eventuality_breaks_compactness` checks both statements. The extra
requirement is external to the bounded grammar.

## Replay and trust

After `lake build Examples.MonitorCompactness`, try this with
`lake env lean --stdin`.

```lean
import Examples.MonitorCompactness
open Temporal.Monitor.Compactness
#check compactness_iff_paths
#check simpleCompactness_iff_paths
#print axioms compactness_of_paths
#print axioms paths_of_simple
#eval (List.range 7).map word
#eval testingTree (fun _ => .next (.not (.atom id))) [true]
#eval testingTree (fun _ => .next (.not (.atom id))) [true, true]
```

The last two calls return true then false. The test first becomes due
at length two.

Both reductions depend transitively on `propext`, `Classical.choice` and
`Quot.sound`. Even the inherited `initial`, `run` and `run_complete`
already have these dependencies. The width and word encoder require no
axioms. The decoder and formula sequence `testsOf` use `propext` and
`Quot.sound`. An axiom report describes these proofs and does not give
a lower bound on the logic required.

No algorithm here chooses an infinite path. Lean functions supply sequences,
tree membership and atoms. The [weak arithmetic experiment](subsystem.md)
uses internal graphs, checked induction and comprehension instances,
and a separate proof that the coded tests agree with these monitors.
For simple monitor codes the [restricted proof transfer](restricted.md)
gives classical proof existence for the closed equivalence. Extracting
an external proof remains open.
