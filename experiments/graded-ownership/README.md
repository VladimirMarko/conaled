# Ownership and fusion design probes

Run from the repository root:

```sh
direnv exec . python3 experiments/graded-ownership/probe.py
```

Use ordinary Python execution, without `-O`, which disables assertions.
This isolated standard-library experiment is outside the integrated Lean build.
It tests candidate design obligations; it implements neither Granule nor mGL.
See the [research assessment](../../docs/research/graded-ownership-and-fusion.md)
for primary sources and adoption decisions.

## Permission identity and two live arrays

A trusted runtime ledger associates a handle with a resource identity and a
positive rational permission. Splitting consumes its handle; joining consumes
two distinct handles for the same resource. Only full permission allows writes.
The probe rejects five misuses: a consumed original handle, a fractional write,
joining a handle to itself, joining different resources, and a consumed child.
The different-resource example has fractions summing to one: numerical grade
accounting alone would accept it. Identity is an additional requirement.

A separate finite exploration enumerates all quarter-unit permission partitions
for two resources: 25 states and 190 generated transitions (including duplicate
edges). It checks conservation and that a full share leaves no other share of
that resource. Token names and histories are quotiented out; this exploration
does not cover stale handles, allocation, deallocation or concurrent schedules.
The scripted ledger cases cover handle consumption separately.

The client checks every pair of arrays of length zero through three over
`{-1, 0, 2}`: 1,600 cases. Both arrays are split for reading; the sums of their
original contents are retained. Exclusive access to A is recovered and A is
updated while B remains shared, then B is recovered and updated. Both complete
ordered arrays are compared with an independently expressed immutable
specification. The original sums matter: reading the already updated A when
updating B would change the specified result.

This is dynamic rejection by a trusted Python object. Handles are guessable
integers and helper methods are public. It is not static rejection, an adversarial
capability boundary, concurrent memory safety, or a proved heap semantics.
It has no freeing, escaping references, reference payloads or allocation failure.
Array storage uses Python lists; mutation does not establish a compiled in-place
realization. A future type system must justify permission conservation and
provenance rather than trusting this ledger.

## Fusion and modeled intermediate storage

For every array of length zero through six over the same alphabet (1,093 cases),
compare mapping `2*x+1`, retaining positive results, and summing with a direct
fused loop. An instrumented fused producer also records the complete ordered
result to catch distinctions a commutative sum would hide.

The materialized baseline retains both its mapped list and selected list, so its
peak intermediate element slots and cumulative intermediate slot allocations
are `n+k`, where `k` elements pass the predicate. The direct fused sum has zero
intermediate list slots and constant scalar state. This accounting excludes the
resident input, Python object/allocator overhead and the instrumentation's output
observer. The ordered observer allocates a tuple and is not the memory-efficient
implementation; `fused_sum` is the direct implementation. These counts apply to
this chosen baseline, not every optimized unfused evaluation strategy. There is
no wall-clock benchmark, heap-byte measurement or universal optimality claim.

An effectful mapping callback increments state inspected by the predicate.
Materialized evaluation retains `(1, 2)`; interleaved evaluation retains `(2,)`.
This separates value equations valid for the pure total example from an
unrestricted rewrite over effects. Lazy divergence and stream `Skip` equivalence
need different semantic tests and are not modeled here.

## Observed output

Validated with the repository development shell on 2026-11-30:

```json
{
  "permission_states": 25,
  "generated_transitions": 190,
  "rejected_misuses": 5,
  "two_array_cases": 1600,
  "fusion_cases": 1093,
  "negative_controls": [
    "cross-resource numeric join",
    "effectful fusion changes result"
  ]
}
```

These finite observations motivate proof obligations; they are not Lean theorems
or exhaustive validation over arbitrary programs, arrays or rational permissions.
