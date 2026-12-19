# When the source determines the buffer

[Issue #1497](https://github.com/VladimirMarko/conaled/issues/1497)
extends [consumer demand analysis](stream-demand.md). A consumer can
place a finite bound on storage for one source even when no such bound
works across sources.

**Decision.** Try the source-independent rules first. When the answer
depends on the source, allow an invariant on the two private cursors.
For left-first zip of two readers of the same filtered producer, the
least sufficient capacity is the largest number of source ticks to
the next accepted yield, provided these times exist and are uniformly
bounded. Include the initial wait. If a wait never finishes or the
waits grow without bound, no finite capacity serves every prefix.

## Fix the observations first

Each consumer tick asks exactly one reader for one token from the
[producer clock](shared-producer.md). Both readers start from the same
seed. Each discards silent tokens until it gets a yield. The zip holds
the left value until the right reader catches up. Filtering happens
inside the producer, so a rejection still costs a tick. The two
occurrences have the same predicate and timing.

An event records the chosen reader, its source token and the optional
consumer emission. A refusal is distinct from an accepted silent tick.
The queue holds one entry per outstanding token. This measure excludes
the held operand, source state, previous snapshots and allocation costs.
A different scheduler, compressed queue or output-only interface needs
its own argument.

## The compilation law

[SourceBound](../../Applications/Progress/DemandCompilation.lean) lets
a proof inspect the private cursors, consumer state and signed difference
of pull counts. The initial difference is zero. The author proves a
bound on its absolute value and closure under one independent step.
The invariant never has to predict the shared implementation's reply.
The older zero-rate proof specializes by ignoring the private cursors.

```text
bounded state ── compile ──► optional event × bounded state
     │                             │
     │ SourceBound.At              │ accepted event, SourceBound.At
     ▼                             ▼
private state ── ideal ────► event × private state
```

The next difference fits, so the bounded machine admits the request.
The frontier law supplies the same reply. This preserves the consumer
state, including held values. The same step gives arbitrary finite
restart and the infinite feedback square. For a fixed consumer, source,
seed and initial consumer state, `sourceBound_iff` also proves the
converse. If every generated prefix fits, take as invariant the states
and differences safe for all finite continuations. This is an existence
proof. It provides no general decision procedure.

## Why the gap is exact

[The matched-reader proof](../../Applications/Progress/SourceDemand.lean)
uses `Gap f I k`. From each boundary in I, the next yield must take at
most k ticks and leave the source inside I again. This entails
productivity. During the left search, the difference of remaining
times to the same yield equals the reader lag. During the hold, lag is
the remaining right cost. The right yield restores equal cursors and
zero lag.

Conversely, start at equal cursors. Each tick before the left yield
increases lag by one, including the yielding tick. A certificate forces
a yield within k ticks. Replaying those ticks on the right restores a
boundary where the same argument applies. Together these directions
give `matched_fits_iff` on the schedules actually generated. For any
delivery of a list in n producer ticks, `paired_delivery` recovers the
diagonal pairs and equal private residuals in 2n consumer ticks.
`compiled_delivery` transfers the pairs at that same cut.

## What can be inferred from a refinement?

[Relational stream refinement](relational-streams.md) supplies the
inequality

```text
physical ticks + ending potential ≤ starting potential + rate × logical ticks.
```

A bound P on potential at every related logical boundary and a renewed
logical gap k give a physical gap P + rate × k. A budget for the first
boundary alone cannot justify repeated use. Check selectivity after
filtering. A productive raw source may reject forever.

In the [checked examples](../../Examples/SourceDemand.lean) the logical
counter keeps odd magnitudes and doubles them. Starting at each even
index costs two logical ticks to the next yield. The delayed producer
refines this computation at rate two with potential at most one.
Transfer gives five slots. Inspecting the physical phase directly gives
four ticks at every boundary. The first yield takes four ticks, proving
minimality. The transfer estimate allows one unit of potential to be
spent that the direct proof shows is unnecessary here.

| Capacity | Observation |
|---|---|
| 3 | The fourth left request is refused. |
| 4 | The first eight ticks leave 1, 2, 3, 4, 3, 2, 1, 0 queued tokens. At tick five the held value is 2. Restart produces (2,2) three ticks later. |
| 5 | The transferred certificate gives the same events. The first two pairs are (2,2) and (6,6). The first n pairs take 8n consumer ticks. |

A second test compares two counters yielding 0, 1, 2 and so on.
One emits immediately. The other waits i silent ticks before emitting i.
Lean proves equality of their observation ideals and productivity of
both. The first fits one slot. The second defeats every fixed capacity
from a single seed. Consequently no source-independent zero-rate proof
can certify this consumer. This failure concerns the clocked queue,
even though the value streams agree.

## What transfers from the completed packet programme?

[The #1474 synthesis](packet-programme.md) computes minimal live
classifiers for finite ordered grammars and a minimum extra tag alphabet
for a known change of release. It asks the author to choose the observations
which must survive. Three choices carry over here.

* **Specify the caller first.** Preserve the phase visible at interruption
  and the order of requests. The two counters show what is lost by
  keeping only the stream of values.
* **Check an implementation against an ordinary reference.** Keep
  independent evaluation executable. Compare the bounded implementation
  with it through one local law, including restart. Quantitative evidence
  can then choose a smaller safe buffer without changing the observer.
* **Separate safety from selection.** Admit a proposed capacity by proof
  before comparing costs. A five-slot proposal is safe even though four
  suffice. If no proof is available, retain independent evaluation or
  negotiate explicit refusal. Retrying the same blocked reader alone
  need not make progress.

The finite packet minimizer and its release tags do not supply a
next-yield bound for an infinite stream. The exact result here minimizes
logical queue entries for one policy. It does not minimize the number
of machine states or cover migration between filters. A future change
of predicate, source clock or demand order requires a fresh certificate.
