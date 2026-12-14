# One operation table for a finite route

For [#927](https://github.com/VladimirMarko/conaled/issues/927) I would
offer automatic derivation as an optional proof strategy for repeated
binary comparisons on a shared observation. Keep tables available for
inspection or an author who already has one. The direct decision procedure
remains a good control and fallback. The [file language](theory-files.md)
and its default behavior stay unchanged.

## Replay

Use the development environment from the repository root.

```sh
lake build Examples.FactoredQuery
lake env lean -EhasSorry -j1 -Dprofiler=true experiments/theory-files/Factored.lean
lake env bash experiments/theory-files/benchmark.sh
```

The [source examples](../../../experiments/theory-files/Factored.lean)
use the original reader. The [benchmark](../../../experiments/theory-files/benchmark.sh)
prints its temporary directory with one generated Lean file and log per check.

## Why one table suffices

Fix a nonempty finite carrier, one label function and a route with at least
one edge. Label each argument separately. A model fits a table when
labelling its output gives the proposed answer on the labelled arguments.
Two models fitting the same table then give equal output labels on any
two related inputs, even when those inputs differ.

Conversely, pick the first representative of each used label. Apply
the first model to representative arguments and label the result.
For any concrete tuple, compare it and its representative tuple to
the **same** right-hand tuple on the first edge. The law gives equal
output labels. Now comparing each tuple with itself propagates agreement
with that table along every subsequent edge. Both arguments work at
arity zero too. [Factor.chain_iff](../../../Examples/TheoryFactor.lean)
checks the equivalence for the original chain and all three arities.

A label outside the image can map to the default representative 0.
No check ever requires it to have that label. This argument relies on
a shared label function and carrier. [Arbitrary matrices](relations.md)
can fail even to be equality of separate labels.

[FactoredQuery](../../../Examples/FactoredQuery.lean) passes the same
source, route and program to `request` and retains both endpoint bounds.
With no proposal, `derived_iff` gives exactly `Certified`. With supplied
rows, first match wins and a missing entry means 0. Only agreement on
used keys matters. The generator is untrusted. `sound` accepts a
successful proposal and `retry_iff` permits direct checking after
failure. Rejection of one proposal alone cannot refute the request.

* [rows.theory](../../../experiments/theory-files/rows.theory) replays
  the same indexed theorem three ways. Deleting all supplied rows
  fails, and the fallback succeeds. In the negative case, even identical
  tables give labels 1 and 0 at related inputs (0,1) and (0,2).
* [extension.theory](../../../experiments/theory-files/extension.theory)
  passes under the supplied observation and fails under edition identity.
  In [route.theory](../../../experiments/theory-files/route.theory)
  making B an endpoint exposes a range failure. The original contract
  permits it as a middle model. Use [pipeline checks](admission.md)
  for stronger requirements.
* [sparse.theory](../../../experiments/theory-files/sparse.theory)
  uses labels 4 and 99. Its shadowed `x` flips the entire two-by-two
  observation table from 4,99,99,4 to 99,4,4,99. Both arguments affect
  the output. The limit at state 2 is zero. The A–D–A route fails even
  though its endpoints coincide. D changes a binary entry at (2,0),
  outside the legal input domain but inside the primitive laws.
  A forged nullary entry fails. An extra entry for unused label 1 passes.

## Cost

The direct binary decision ranges over four inputs per edge. For N
values there are N⁴ combinations before short-circuiting implications.
Factoring checks N² tuples per model occurrence. It also pays for
representative searches or supplied row lookups. Both use list-based
model tables. Enumeration counts alone cannot predict kernel time.

The [generator](../../../experiments/theory-files/GenerateBench.lean)
uses two parity tables returning 0 for like parity and respectively
1 and N−1 otherwise. Observe parity with labels 4 and 99. For distinct
labels use the first table on both sides with identity observation.
Both series use even N. Each comparison proves the identical one-edge
`Chain` within its series. All import the same model definitions and
generic proofs. The checks still pay to reduce the models. There is
no theory file, program evaluation or range test in these timings.

One Lean 4.35.0 run with built imports took 33 seconds for 24 generated
proofs including startup and profiling. Columns with triples give
direct / derived / supplied. Construction materializes only the proposed
rows. Generation times the proof templates in microseconds before file
naming and output. Small values include timer overhead and first use
costs. The last column gives Lean's type checking counter, including
kernel work. It excludes imports and can overlap other counters.

| Labels | N | Construct µs | Generate µs | Check ms |
|---|---:|---:|---|---|
| Parity | 2 | 110 | 10.3 / 5.2 / 182 | 5.54 / 7.25 / 5.74 |
| Parity | 4 | 24 | 1.2 / 0.6 / 24 | 26.6 / 13.7 / 15.7 |
| Parity | 6 | 23 | 1.1 / 0.6 / 23 | 107 / 40.3 / 41.1 |
| Parity | 8 | 25 | 1.1 / 0.5 / 23 | 349 / 96.4 / 98 |
| Distinct | 2 | 21 | 1.4 / 0.6 / 29 | 7.03 / 4.07 / 4.38 |
| Distinct | 4 | 62 | 1.2 / 0.6 / 86 | 22.5 / 9.15 / 16.1 |
| Distinct | 6 | 149 | 1.1 / 0.6 / 179 | 84.1 / 20 / 59 |
| Distinct | 8 | 296 | 1.0 / 0.5 / 301 | 283 / 50.8 / 174 |

Count source bytes before appending instrumentation. Combined nodes sum
`Expr.numObjs` over each type and body, including the auxiliary decision
theorem. Shared objects across these four counts can be charged again.
Imported helpers are excluded. This measures the expression representation
in memory. It does not measure peak memory or serialized bytes.

| Labels | N | Source bytes | Combined nodes | Elaboration ms |
|---|---:|---|---|---|
| Parity | 2–8 | 221 / 218 / 300 | 165 / 172 / 331 | 3.0–3.3 / 3.9–4.4 / 5.4–5.8 |
| Distinct | 2 | 236 / 234 / 304 | 161 / 164 / 311 | 2.96 / 4.29 / 5.35 |
| Distinct | 4 | 236 / 234 / 583 | 161 / 164 / 563 | 3.32 / 3.86 / 10.4 |
| Distinct | 6 | 236 / 234 / 1043 | 161 / 164 / 986 | 2.97 / 3.77 / 21.9 |
| Distinct | 8 | 236 / 234 / 1687 | 161 / 164 / 1550 | 3.16 / 4.46 / 35.2 |

Derived checking won on these larger fixtures. Supplying all N² rows
for identity quickly enlarged the proof. At N = 2 even the ordering
of small timings varied across runs. There is no general crossover
estimate here.

In the separate source replay the first three proofs took 3.58, 3.61
and 3.58 seconds of type checking in supplied, derived and ordinary
order. The whole file took 95.6 seconds in that counter. This includes
reducing the request and checking bounds as well as the operations.
Isolated savings give little guidance about that combined cost.
[Reusing checked token rows](reuse.md) isolates a large part of that cost
and avoids repeating it in subsequent proofs.
