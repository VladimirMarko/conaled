# When two consumer lists wake together

Use a sorted union when activating two large buckets from a
[ranked directory](rank-users.md). On 513 gates that read both
inputs, this changes the initial queue from 132,353 to 514 rank
comparisons. The rule has a limit. Discovering another consumer
during execution still requires putting it into the current queue.
The chain example has hundreds of these later notifications, each
with just one rank.

## What can be merged

In the [frontier calculation](../../Applications/Parallel/PrefixUnion.lean)
a queue and a second increasing list merge by exposing the smaller
head. Equality emits the head just once and advances both lists.
An empty argument returns the entire other list unchanged. Every
comparison consumes at least one rank and creates exactly one output
cell. For lengths a and b, `work` bounds comparisons by a+b−1 with
truncated subtraction, and also by the output length. Membership and
strict order give `exact_queue`, equality to repeated insertion on
strictly increasing arguments.

The ranked directory emits distinct ranks in **decreasing** order.
`offer` takes that order as a precondition. For an empty bucket return
the queue. For an empty queue reverse the bucket. For a singleton
merge directly. Otherwise compare the largest incoming rank with
the smallest pending rank. If strictly smaller, reverse onto the
queue in one pass. Otherwise reverse and merge. `offer_spec` recovers
the exact queue with no requirement of disjointness. The extra test
raises the bound to a+b.

For two active inputs, reverse the first list and offer the second.
An inactive input requires no directory lookup. `together_bound` limits
tests to the total number of active entries and reversal plus merge
cells to twice that number. Duplicate operand arcs have already
collapsed into a single map entry. `together_eq` gives the old ranked
start and `Reader.start_eq` relates it to the original list directory
by membership alone.

The [editable chain](../../Examples/WordUnion.lean) uses that start with
the same dynamic scheduler as before. `update_eq` gives equal devices
and all later events including their comparison counts. `projected`
compares related devices with the list implementation, retaining
ordered gate numbers and change flags. The initial cost differs.
Patch commands keep their original source check. By function equality
`command_eq`, every subsequent command sees the same device as
before. `observed` gives agreement with fresh lookup at every position
after arbitrary histories, including misses.

## Price of dispatch

The [driver](../../Examples/WordUnionWork.lean) compares logical work
on persistent lists. All routes pay the same active trie paths as
in the [directory experiment](rank-users.md). Allow a map node visit
and a list cell per extracted key. The directory and measured store
are shared inputs to this comparison. Rank comparison means one pair
of examined heads, including equality. Charge one per such comparison
and one per new queue cell. For insertion count each rebuilt prefix
cell and one new cell for a missing rank. On equality allow sharing
from the matching cell. A merge copies each emitted head until one
side empties, then shares the surviving suffix.

For the two-input start, insertion also appends the two buckets before
processing them. Charge a visit and copy per left cell. Each reversal
costs three per rank, one visit, one cons and one further visit for
the explicit length counter. The direct merge with reversal pays no
dispatch. Allow three list shape tests for `offer` even on short
circuits, plus the rank comparison when used. Ignore common activation
tests, loop control, diagnostic replay, scalar counter arithmetic and
record wiring. These are operation counts. They omit machine stack,
physical allocation and elapsed time.

## Replay

Run from the repository root.

```sh
direnv exec . lake build Examples.WordUnionWork
printf 'import Examples.WordUnionWork\n#eval StackMachine.Wiring.Incremental.Chain.Joined.display\n' | direnv exec . lake env lean --stdin
```

First give the pending length, incoming length, resulting length and
insertion comparisons and cells. The next two triples show comparisons,
reversed cells and merge copies for unconditional reversal and merge,
then for `offer`.

```text
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
[513, 0, 513, 0, 0, 0, 0, 0, 0, 0, 0]
[0, 513, 513, 512, 513, 0, 513, 0, 0, 513, 0]
[513, 1, 513, 1, 0, 1, 1, 1, 1, 0, 1]
[513, 1, 514, 513, 514, 513, 1, 513, 513, 0, 513]
[513, 2, 513, 1025, 1023, 513, 2, 513, 514, 2, 513]
[513, 2, 515, 2, 2, 2, 2, 2, 1, 2, 0]
[513, 2, 513, 3, 1, 2, 2, 2, 3, 2, 2]
[513, 513, 1026, 513, 513, 513, 513, 513, 1, 513, 0]
[513, 513, 1026, 132353, 132354, 1025, 513, 1025, 1026, 513, 1025]
```

The empty cases precede four tests on 0 through 512 with singleton
zero, singleton 513, incoming [512,511] and, after shifting the queue
up by 513, [1,0]. Then offer [1,0] to the original queue. Finally
offer the entire original range below the shifted queue and interleave
descending odd ranks with increasing evens.

* At singleton zero, insertion finds an equal head in one comparison
  and allocates nothing. The dispatch spends five units, including a
  redundant copy, tying unconditional reversal and merge. At 513
  insertion must copy all 513 pending ranks and append. The singleton
  branch shares the incoming tail but pays for dispatch.
* When all b incoming ranks precede a nonempty queue and b ≥ 2,
  the extra test saves b comparisons and b merge copies. The cost is
  3b+4 versus 5b. This ties at two and wins above two, though simple
  descending insertion costs just 2b. If the test fails, dispatch
  adds four to reversal and merge. The [1,0] overlap at the head
  costs four for insertion and 14 with dispatch.

Next, both inputs change on n independent gates reading both inputs.
The first three fields now give the two bucket lengths and the queue
length. Then come insertion comparisons and copies, the dispatched
triple including both reversals, gates visited, changed and subsequent
queue comparisons.

```text
[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0]
[2, 2, 2, 4, 3, 3, 4, 2, 2, 2, 0]
[4, 4, 4, 13, 10, 5, 8, 4, 4, 4, 0]
[5, 5, 5, 19, 15, 6, 10, 5, 5, 5, 0]
[6, 6, 6, 26, 21, 7, 12, 6, 6, 6, 0]
[513, 513, 513, 132353, 131841, 514, 1026, 513, 513, 513, 0]
```

Insertion spends n−1 comparisons and n cells on the first bucket.
Each second-bucket rank i costs i+1 comparisons and i copies.
For n ≥ 2 the totals including append are n²+4n−1. Merging costs
8n+4 including dispatch, the failed shortcut, 2n reversals at
three units each, n head comparisons and n copies. They tie at 44
for n = 5. At 513 the totals are 265,220 and 4,108 before common
extraction. No later notifications add ranks on this graph.

Return to the 513-gate chain. For each of the original xx
and patched yy starts, change x alone and then both inputs from the
same saved version. The first eight fields follow the previous block.
The last five give visits, changes, subsequent entries enumerated,
later comparisons and later queue allocations.

```text
[512, 0, 512, 511, 512, 0, 512, 0, 513, 513, 512, 511, 1]
[512, 1, 513, 1023, 1025, 512, 512, 512, 513, 513, 512, 512, 0]
[511, 0, 511, 510, 511, 0, 511, 0, 512, 512, 511, 510, 1]
[511, 2, 513, 1022, 1024, 513, 513, 512, 513, 513, 512, 512, 0]
```

The first gate uses one input twice. Flipping x alone changes the old
first bit and leaves the patched bit intact. Both branches remain
queryable. Each nonfinal changed gate adds one downstream notification.
These remain single insertions under both policies. Each either
meets the next pending rank at its head or enters an empty queue.
When both inputs change, the one or two final bucket entries still
require walking most of the first queue. The initial merge does
nothing to batch discoveries whose existence depends on earlier
measure changes.

## Can later insertions undo the saving?

Add a second layer to the parallel case. Each of n new gates reads
its corresponding first-layer gate twice. Use the chain columns.

```text
[513, 513, 513, 132353, 131841, 514, 1026, 513, 1026, 1026, 513, 262656, 263169]
```

Changing both inputs changes every first-layer gate. Removing rank
i leaves n−1 pending ranks. The only new user, rank n+i, comes
after all of them. Both arcs lead to a single notification. Appending
that rank costs n−1 comparisons and n list cells. Thus even with
only 4n operand arcs, the later queue work alone costs n(n−1)
comparisons and n² cells. At n = 513 these later insertions cost
more than either initial strategy. The merged start removes one
source of quadratic work. The complete scheduler still has another.
