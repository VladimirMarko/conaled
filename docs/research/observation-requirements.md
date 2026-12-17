# Which requests survive projection?

For #1367 and #1362, the first answer of the successor/query pair has a
one-instruction ordinary implementation. Skipping the query also preserves
delivery of that answer when the query always completes and the reader only
observes answers. A reader counting completed queries can tell the difference
even then. These are separate certificates.

## Replay without search

Build `lake build Examples.ObservationRequirements` and run
`bash experiments/expressions/words/replay.sh` in the project shell.
[The library client](../../Examples/ObservationRequirements.lean) imports
the [original construction](../../Examples/SelectedObservation.lean).
Use `#reduce` on `uses .both exposed` in its namespace, or supply the
provider to `admitCode` and prove its successful result by reduction as
in `effective`. No solver or catalogue participates in `replay`. Check a
proposed ordinary code by giving it as `c` in the equality premise.
The directly written successor needs only its own evaluation equation.

| Request on (successor, query) | Surviving query sites (output, unary depth) | Realization |
| --- | --- | --- |
| first | none | ordinary with zero standing for the unused capability, or direct successor |
| second | second, 0 | supply code and its law, or stay relative |
| whole | second, 0 | same provider, pair encoded by Nat.pair |
| whole after substituting query for input | first, 1 and second, 0 and second, 1 | one provider law, three uses |

The source always contains the query. `Source.normalize_correct` justifies
selecting components before lowering for total mathematical answers, as
distinct from the stack [slice compiler](../../Applications/Stack/DemandCompiler.lean).
`sites` records every query on the surviving unary paths. A supplied
`Scalar.OrdinaryPrimitive` implements all of them by `toOrdinary_correct`.
Without one, `no_sites` and `Source.lower_without_query` discharge clean
coordinates. Recompute after substitution. A previous first-coordinate
certificate no longer applies. The right component now requests the oracle
on its own result as well as on the input.

A refusal lists premises for this route only. Even the plus-two instance
would be refused without a provider. `relative_pair` works with the total
halting answer. For ordinary uniform code the second component is impossible
by the halting separation. Postcomposing any proposed whole code with right
would implement that second component. This proof says nothing about one
fixed input. An actual divergent computation in the omitted position instead
makes the strict projection undefined, as checked by
`SelectedObservation.strict_pair_not_total`.

## Evaluation permissions

[The laws](../../Applications/OracleComputation/Permissions.lean) quantify
over deterministic finite plans with a fixed partial oracle and a write-only
transcript. A view takes a completed log and answer. Refinement includes the
left successful observations in the right ones. Equivalence requires both
inclusions. For completed runs `Runs.compare` reduces inclusion to equality,
which also gives its converse. `Runs.context` appends the actual consuming
run at the same value. A prefix comparison alone need not survive appending
a log. For instance a view that hides logs of length at most one distinguishes
zero from one after appending a single request.

| Change | Value wiring | Additional check with consumer log s and fixed final answer |
| --- | --- | --- |
| Suppress ignored producer | weakening | compare t ++ s with s |
| Repeat producer instead of copying | contraction for shared result | compare t ++ t ++ s with t ++ s |
| Reverse independent producers | exchange to retain argument order | compare t ++ u ++ s with u ++ t ++ s |

The table uses completed runs. Determinism makes repeated answers equal.
Only the named wiring is used in each comparison. There is no inference
from a Cartesian value representation to structural laws on effects.
For partial answers alone, `suppress` always gives forward refinement.
Given a completing consumer, `force_iff` requires exactly completion of
the ignored producer for the reverse inclusion. `total_answer` and `stuck`
separate the cases. The plans are the strategies implemented by
[the two relative codes](../../Applications/OracleComputation/Realization.lean).
With result and count, exchanging two successful calls works while skipping
or repeating one fails. Recording order defeats exchange at distinct inputs.
`coarse` transports exchange through two postprocessings, retaining just
parity. This uses the same runs. Changing the provider itself needs new
trace evidence as [the two substitutions](execution-choices.md) illustrate.
No assertion covers stateful reads or effects before divergence.

## A weaker word evaluator

[Wiring](../../experiments/expressions/words/Wiring.lean) uses the
[existing expression and summary law](../../experiments/expressions/words/Order.lean).
The evaluator takes one port at a leaf, passes the suffix to the next child,
then applies carry. The gate cannot inspect that suffix. With inputs a,b,c
in order, a(bc) needs no structural operation. For abbc, ac and cab supply
respectively a copy of b, omission of b, or a rotation, all on already
available values. `Fits` checks the route uniformly over types. Distinct
natural labels refute straight wiring in the last three cases. This is
necessity for matching ports, not minimality among all algorithms for a
specific word algebra. The original named frontend allows arbitrary reuse.
Its Cartesian stack pairing duplicates the environment even for a(bc).
The ordered interpreter requires no Cartesian interface. It is implemented
in Lean, without claiming linearity of the host or changing the stack backend.

## Costs and limits

* Setup supplies the source once, the pairing convention and any primitive
  implementation with one uniform law. The relative route takes its oracle
  from the setting. No capability discovery is charged or performed.
* In a traversal of the retained scalar trees, first and second each have
  two nodes, whole four, exposed whole six. Site output sizes are 0, 1, 1
  and 3. Depth increments map over child lists and may cost quadratic work
  on nested queries. Normalization, code emission and reporting can traverse
  separately. No shared normalization or incremental cost bound is assumed.
* Proof setup includes one argument by induction for absence, the scalar
  compiler laws and a three-request case split. A successful client replay
  uses one equality by reduction and one application of the general law.
  The impossibility proof is separate. Ordered wiring uses one induction
  and one existing summary square. These count obligations, not kernel time.
* `sizes` checks relative syntax token counts 1 for direct successor versus
  5 for normalized first (input reconstructed from two projections), 11
  for whole and 15 after substitution. Provider expansion can change them.
  Direct code does no site analysis. A fitted word with k leaves consumes
  k values and applies k−1 gates by binary tree shape, excluding routing,
  list construction and gate internals. No native performance claim follows.
