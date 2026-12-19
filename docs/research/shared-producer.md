# Sharing a producer between two readers

[Issue #1490](https://github.com/VladimirMarko/conaled/issues/1490)
asks when a compiler may replace two copies of a pure stream computation
with one producer and a buffer. In [relational zip](relational-zip.md)
one consumer decides which independent input to pull. Here two readers
decide independently when to pull the same input.

**Decision.** Use bounded sharing transparently only with a proof that
the readers' pull counts differ by at most the capacity at every prefix.
Otherwise retain independent evaluation, or give the caller an explicit
refusal and retry protocol. This establishes a compilation option. No
automatic rewrite or new syntax is installed.

## Which observations must commute?

Start two deterministic copies at the same seed. Each request names a
reader and advances just its copy. A single cursor alone fails immediately
on a counter starting at zero. Requests L,R should return 0,0 and a bare
cursor returns 0,1.

[Fanout](../../Applications/Progress/Fanout.lean) keeps the source at the
further of the two positions. A reader first takes its oldest owed reply.
If none is owed, advance the source once and queue the same reply for the
other reader. At most one queue contains entries. For every finite request
list the following comparison commutes on reachable states.

```text
shared frontier (i,j)  ── run share ──► tagged replies × frontier (i',j')
         │ Represents                        │ equality × Represents
         ▼                                   ▼
two cursors at (i,j)   ── run copies ─► tagged replies × cursors (i',j')
```

The vertical relation uses the common seed and both positions as witnesses.
The proof can reconstruct the missing suffix from the seed. Execution
uses the queue. The one-request law lifts to arbitrary chunks in
`replay`, so resuming after either reader overtakes the other preserves
the comparison. `square` uses the feedback solution law for infinite
demand. Tagged replies agree even if one reader is starved. Eventual
service would require a scheduling hypothesis.

For a producer that can take silent steps, `clock` issues one token per
transition. A silent step consumes a slot just like a yield. Project to
one reader and discard silence to obtain its visible prefix.
`observe_reader` agrees with the sequence observation at that reader's
tick count. `receive_delivery` identifies its virtual residual at an
exact delivery boundary. The shared cursor may already be further ahead.
Taking the downward closure over all finite schedules gives the original
observation ideal by `meaning`, even for permanent silence.

In the [checked example](../../Examples/SharedProducer.lean), `pipeline`
composes this result with the [filter and map square](relational-streams.md).
Each reader sees the independently interpreted pipeline. At four ticks per
yield the two readers can interpret the same magnitudes with independent
signs. An output-only coalgebra agrees at those boundaries, but it cannot
expose pauses inside an interval of four ticks.

## What is saved and what must be stored?

[FanoutCapacity](../../Applications/Progress/FanoutCapacity.lean) meters
source transitions. After i and j pulls, copies make i+j calls and sharing
makes max(i,j), saving min(i,j). Exactly |i−j| tokens remain queued.
These counts exclude source state, prior snapshots, caller outputs and
list traversal. Appending and measuring lists can take time proportional
to their length. The result gives no wall-time or allocation guarantee.

| Tick requests | Visible L | Visible R | Shared calls | Copy calls | Peak slots | Final slots |
|---|---|---|---:|---:|---:|---:|
| LLR then RRRLL | 2 | 2 | 4 | 8 | 2 | 0 |
| LLLL then RRRR | 2 | 2 | 4 | 8 | 4 | 0 |
| Eight L then four R | 2, 6 | 2 | 8 | 12 | 8 | 4 |

Starting within capacity, `accepts_iff` characterizes exact replay including
the residual, and `no_refusal_iff` characterizes absence of refusals.
Both require the lag bound on every prefix, including the starting state.
From an empty cache `peak_iff` expresses this using actual unbounded queue
occupancy. For any capacity k, k+1 left pulls followed by k+1 right pulls
overflow despite equal final demand.

A full cache allows a lagging reader to drain an entry. The leader gets
an outer `none` with unchanged state. An accepted silent tick produces
`some (reader, none)`. At capacity one, LLRL on the counter returns
0, refusal, 0, 1. At zero capacity even the first request is refused.
`safe_replay` proves the bound and exact agreement with unbounded execution
on the accepted subsequence. The caller must arrange retries.

Finally, consider an arbitrary n-bit tape followed by zeros. After n left
pulls every tape has the same exhausted source cursor. The right reader
can still recover the entire word. Any finite checkpoint from which a
decoder alone can recover every such word must therefore distinguish at
least 2^n states. This information bound allows no auxiliary input or
replay from an external seed. Particular generators may admit compression
or recomputation. The result concerns pure streams and makes no claim
about duplicating effects, termination signals or concurrent access.
