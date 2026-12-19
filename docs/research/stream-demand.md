# Deriving buffer capacity from stream consumers

[Issue #1492](https://github.com/VladimirMarko/conaled/issues/1492)
asks whether a compiler can justify bounded sharing before running the
program. [The shared producer](shared-producer.md) gives an exact test
on a request schedule. The new rules derive a sufficient capacity from
the consumer that generates that schedule. They need no lookahead into
source values.

## A case where the compiler can decide

Let L and R read two occurrences of the same counter starting at zero.
Each zip asks its left child until it emits, holds that value, then asks
its right child until it can add the two values. Consider this pipeline.

```text
pair   = zipWith (+) L R
middle = zipWith (+) (filter (≥ 3) pair) R
plan   = zipWith (+) L middle
```

The [checked example](../../Examples/StreamDemand.lean) uses a single
cursor for all L occurrences and a second cursor for all R occurrences.
The first inner sum is 1, so the filter retries. The next sum is 3.

| Tick | Request | Reply | Slots after tick | Consumer action |
|---:|:---:|---:|---:|---|
| 1 | L | 0 | 1 | Hold outer 0 |
| 2 | L | 1 | 2 | Hold inner 1 |
| 3 | R | 0 | 1 | Reject 1 |
| 4 | L | 2 | 2 | Hold inner 2 |
| 5 | R | 1 | 1 | Keep 3 |
| 6 | R | 2 | 0 | Emit 5 |

Two slots suffice for every continuation. One slot refuses the second
pull. Stopping after tick two and resuming exercises both held values.
The queue bound counts outstanding source tokens only. Held operands,
consumer state, source state and allocation costs are separate.

## How the local rules work

A [consumer](../../Applications/Progress/Demand.lean) chooses a reader
from its current state. One external tick delivers one source token to
that reader and may emit a consumer result. Count a left pull as +1 and
a right pull as −1. A certificate has signed rate r, capacity k and an
invariant relating the state to a signed residual z. Start at z = 0.
Add the pull's sign on every tick and subtract r on an emission. The
local proof must preserve the invariant for every reply and bound |z|
by k. Thus after n emissions the pull difference is n·r + z.

| Consumer | Rate | Residual bound | Reason |
|---|---:|---:|---|
| L or R | +1 or −1 | 0 | Each token is emitted |
| Left-first zip of (m,k) and (n,l) | m+n | k+l+abs(m) | Add both residuals and m while holding a left output |
| Arbitrary filter/map of (0,k) | 0 | k | Dropping an emission changes no charge |
| Keep every second emission of (m,k) | 2m | k+abs(m) | Carry m between the first and second emissions |

For the example, the pair has rate zero and bound one. The filter
inherits both. The middle zip has rate −1 and bound one. The outer zip
therefore has rate zero and bound two. At zero rate the residual is the
actual pull difference. Arbitrarily many rejected pairs are safe, even
if the filter never emits. A capacity certificate alone gives no
productivity or fairness guarantee.

The rules are sufficient and may overestimate a peak. For example,
sampling every second L token against a zip of R with R gives bound
four by addition. The first eight ticks in the example follow LLRR
twice and use at most two slots. With the clocked producer from
[relational streams](relational-streams.md), even a silent source
transition is a token. The sampling phase counts child emissions.
A child emitting a silence token differs from a child emitting nothing.

## Compilation and restart

[DemandCompilation](../../Applications/Progress/DemandCompilation.lean)
closes a consumer over two private copies or over the bounded machine.
The consumer chooses its next reader online. External demand controls
how many ticks run before a pause. An external scheduler that overrides
the reader choice needs its own proof.

```text
bounded state  ── compile, run ticks ──► optional events × bounded state
      │ Bound.At                              │ some × Bound.At
      ▼                                       ▼
private state  ── ideal, run ticks ────► events          × private state
```

The vertical comparison pairs each private event with its accepted
counterpart. An event records the reader, source token and optional
consumer emission. The relation keeps the same consumer residual on
both sides, relates the shared frontier to the two private cursor
positions and witnesses the signed invariant. Starting from a common
seed and a zero-rate invariant at zero, the next residual bound proves
that the bounded machine permits the chosen pull. The shared producer's
step law then supplies the same reply to both consumers.

`Bound.resume` proves the prefix condition of #1490 for every finite
chunk, exact event agreement and the relation at the updated positions.
`Bound.square` lifts the same step through the feedback solution law to
infinite ticks. Neither proof assumes the future schedule as input.

## When to leave copies in place

A failed structural derivation leaves the question open. For example,
filter L until true and zip it with R. On constant true the requests
alternate and one slot suffices. On constant false the first k+1 ticks
all pull L, defeating capacity k for every k. This refutes a uniform
source-independent certificate for that consumer. A source-specific
proof can still exploit the first case.

Even matching selectivity on both branches is insufficient. Feed both
filters k false tokens followed by true. Left-first zip requests k+1
left tokens followed by k+1 right tokens. Both cursors finish level
while the peak exceeds k. The `transient` theorem derives this schedule
from execution and applies the shared producer's burst counterexample.

Use transparent bounded sharing when the prefix condition is proved.
Otherwise preserve private evaluation unless the caller explicitly
accepts refusal and retry. A refused tick is observable and leaves the
consumer unchanged. This experiment provides compositional Lean rules
and a checked compilation function for two readers of a pure source.
It adds no automatic search, syntax or general policy for effectful
sources, multiple independent schedulers or larger sharing graphs.
