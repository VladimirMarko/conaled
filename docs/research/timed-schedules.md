# One schedule policy for a timed transaction request

The [scheduler](../../Examples/Timed.lean) in #1371 takes the
[transaction example](transaction-witness.md) and asks which implementations
can promise a response by a deadline. The caller offers one schedule or a
list of alternatives. Choose **one policy before learning which offer occurs**.
At runtime that policy sees the hold signal. A successful choice must work
on every listed offer.

## Requests

Two initially false cells are shared. A reads the second and sets the first.
B reads the first and sets the second. A third attempt aborts with no public
write. Its private computation is outside the model. A fourth pending key
has no action or reply. The weaker client reads the store at the deadline
and wants both bits true. It can inspect writes before batch delivery.
The stronger one wants those bits, the reported reads, A and B committing
in that delivery order and the third abort report, all by the deadline.

The independent serial specification comes from `cell` and `Client.spec`.
A sees the value in the second component and B sees the first, so the two
reports enter the product in reverse field order. The specification admits
any common strict serial explanation of the reads and endpoint. It does
not require serialization in report order. All invocations start at zero.
For results available by tick n the observer uses a common response cutoff
n, with no real-time precedence among overlapping invocations. This suffices
even for earlier responses because there are no later invocations. A pending
key's cutoff is bookkeeping. Intermediate machine fields are visible to
tests. The strong caller receives the batch only when complete.

## Two programs

One service round executes one list of instructions, in order, with no
interleaving or observation inside the round. Both recipes require atomic
field writes, private read registers, reliable ordered reporting and no
outside changes. The early recipe also needs two reads in one round and
two disjoint writes with their commit records in another when unrestricted.
A caller can hold B's read until A publishes. This forces the early recipe
to use the same single-operation rounds as the ordered one.

| Recipe and hold signal | Rounds in order | First weak success | First complete batch | Reports A, B |
|---|---|---:|---:|---|
| Early, free | read both, publish both, discard | 2 | 3 | false, false |
| Ordered, either signal | read A, publish A, read B, publish B, discard | 4 | 5 | false, true |
| Early, held | same as ordered | 4 | 5 | false, true |

The free early batch forces B before A on the first cell and A before B on
the second. `serial_test` uses the proved impossibility and the positive
common witness from #1364. In `conflict`, with three ticks, each of speed
and eventual serial accuracy can be obtained separately. Neither program
delivers both. At four ticks `lost_abort` shows what an endpoint and read
check still misses. At five, ordered works. Dropping the read requirement
alone admits the complete early batch at three. Failure atomicity here
depends on discard leaving the store alone. A commit is a model event,
with no persistence or acknowledgment guarantee after a crash.

## Backward calculation

The clock counts completed rounds through an inclusive deadline n. After k
idle ticks, service advances by one round each tick. The [idle schedule
law](clock-change.md) gives n − k rounds, truncated at zero. For positive
work w this covers w exactly when k + w ≤ n. Thus a change of startup
delay leaves the eventual reports and store alone. It translates the first
successful delivery by the same delay. Eventual service with no uniform
bound cannot promise a finite absolute deadline (`no_bound`).

`prefixes` checks the actual instruction interpreter against a separate
table of milestones for every deadline, delay, hold bit and policy.
`weak_iff` needs service through the last write. `strong_iff` requires
one more round and either the ordered recipe or the hold. The
[relation law](../../SquareKit/RelationTransport.lean) for requirements
pulls this check back through execution and permitted offers. Every offer
has exactly one result at every cutoff because execution is a total fold.
The relational requirement alone would silently accept no offers.
`selection` separately requires a nonempty list and externally supplied
availability. The executable filter is sound and complete for these two
programs. It does no search over other protocols.

`selected_runs` checks the ordered answer on a free start and a held
start delayed one tick at deadline six. `changed_clock` also tests adding
a delayed free start at five. Even one such possibility invalidates that
promise. `conditional` leaves the exact availability premise for ordered
execution on a free start at five. A missing primitive warrants a conditional
answer until its implementation is justified. The Boolean input records
a caller assertion, with no proof that a particular runtime supplies it.

Run `direnv exec . lake build Examples.Timed`. For an executable probe, use
the following with `direnv exec . lake env lean --stdin`.

```lean
import Examples.Timed
open Examples.Timed
#eval (List.range 7).map fun n => (n, choose [⟨false,0⟩] n (fun _ => true), choose [⟨false,0⟩,⟨true,1⟩] n (fun _ => true))
#eval byDeadline .ordered ⟨false,0⟩ 4
#eval byDeadline .early ⟨false,0⟩ 3
```

The first list admits ordered at five and six, the second only at six in
this probe. These are logical rounds in a Lean implementation. Realizing
them on an external runtime would require bounds on service, reporting,
interference and the resources for each round. #27, #196, #225 and #754
remain separate from this bounded selection result.
