# Delaying the tail of a pending queue

[Combining input buckets](joint-start.md) removes one quadratic cost.
A later notification can still cross a long queue. If new ranks
keep increasing beyond its end, we can extend that queue one cell at
a time. This makes the later queue work linear in the operand arcs of
the two-layer example.
The price depends on their order, even at fixed fan-in and fan-out.

## Refining the frontier

The [queue](../../Applications/Parallel/PrefixPending.lean) stores a
front list, a reversed rear list and an upper bound on every pending
rank. Its view appends the rear in forward order to the front.
Initialize from the merged start by reading the last rank, using
zero on empty input. A strict increase over the bound suffices to
cons onto the rear. Popping leaves the bound unchanged. A stale high
bound can miss an opportunity to append, but cannot admit a duplicate.

Check the front head first. A smaller rank goes before it, and an
equal rank already has a place. When neither shortcut works, use
ordinary insertion on the view and empty the rear. This includes
possible duplicates inside the rear. With no rear, use the front
as is. Pop by taking the front head, reversing the rear only when
the front is empty. Thus an empty front alone never signals completion.

For any bounded queue, `added` and `popped` give the same view
as ordinary insertion and head removal. `agrees` lifts these steps
through every fuel limit, gate reader, seed, user lookup and old
store. The store and the entire ordered sequence of gate numbers
and change flags agree. Comparison counts can differ. For a strictly
increasing start, `transfer` supplies the bound. When user lookup agrees
with the directory of a ranked graph, `ordered` proves that each visit has a strictly higher rank
than the preceding one, even when a fuel limit truncates execution.
Neither scheduler looks up users of an unchanged gate.

In the [editable chain](../../Examples/WordPending.lean), `feed_eq`
applies `transfer` to the same merged start and ranked index.
`applyFeed_eq` gives equality of command functions, retaining the
old patch check. Thus an arbitrary mixed history still admits fresh
lookup at every position. The replay queries two branches from the
same installed version and checks their first bits disagree after
a change to just the first input.

## What is charged

Keep the [previous prices](joint-start.md#price-of-dispatch).
Both routes pay for the same gate work and initial union. On the layered graph with 513
first-layer gates with both input buckets active, this union costs
4,108 before common extraction. Each active map entry enumerated
costs a node visit and one extracted list cell in both routes, plus
the common trie paths. Later notifications enumerate one such entry
per distinct consumer of each changed gate. Both routes pay one
head removal per visit and the same final termination check.

Count one rank comparison per examined rank, including the equality
decision on that rank, as in [enqueue](../../Applications/Parallel/PrefixQueue.lean).
The new count includes the cap test and any repeated examination of
the front head in fallback. Count insertion cells up to the shared
suffix. Each rear push adds one cell. Separately count rear cells
reversed and front cells recopied to materialize a nonempty rear.
Each costs a visit and a new cell. A popped minimum shares the
remaining front. Live pending cells equal the logical queue length
between operations. A retained version may keep previous cells alive.
The queue also holds a second list pointer and one scalar bound.

For a conservative comparison charge the new route an extra initial
visit per pending rank plus one for the empty case, one front shape
test per notification, one rear shape test per fallback and one
additional test per pop, even when the front is nonempty. Allow one
more for termination. This allowance covers list cases. Both routes
ignore machine branches, scalar arithmetic,
record wiring, diagnostic replay and physical allocator behavior.

## Replay and controls

Run the [driver](../../Examples/WordPendingWork.lean).

```sh
direnv exec . lake build Examples.WordPendingWork
printf 'import Examples.WordPendingWork\n#eval StackMachine.Wiring.Incremental.Chain.Joined.showPending\n' | direnv exec . lake env lean --stdin
```

Read each row in three groups.

* Initial queue length, visits, changed gates and later notifications.
* Ordinary later comparisons and insertion cells.
* New later comparisons, cap tests included in them, fallbacks,
  insertion cells, rear cells reversed and front cells recopied.

```text
[1, 2, 2, 1, 0, 1, 1, 1, 0, 1, 1, 0]
[1, 2, 2, 1, 0, 1, 1, 1, 0, 1, 1, 0]
[8, 16, 16, 8, 56, 64, 15, 8, 0, 8, 8, 0]
[8, 16, 16, 8, 35, 36, 42, 7, 6, 29, 1, 6]
[65, 130, 130, 65, 4160, 4225, 129, 65, 0, 65, 65, 0]
[65, 130, 130, 65, 2144, 2145, 2208, 64, 63, 2081, 1, 63]
[513, 1026, 1026, 513, 262656, 263169, 1025, 513, 0, 513, 513, 0]
[513, 1026, 1026, 513, 131840, 131841, 132352, 512, 511, 131329, 1, 511]
[513, 513, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
[512, 513, 513, 512, 511, 1, 512, 1, 0, 1, 1, 0]
[513, 513, 513, 512, 512, 0, 512, 0, 0, 0, 0, 0]
[511, 512, 512, 511, 510, 1, 511, 1, 0, 1, 1, 0]
[513, 513, 513, 512, 512, 0, 512, 0, 0, 0, 0, 0]
```

For n = 1, 8, 65 and 513, the first n gates each read both
inputs. Each of the next n gates uses one first-layer result twice,
giving 4n operand arcs but just n later notifications when all gates
change. Each pair of rows assigns those later users in increasing
and decreasing order respectively. Both start from the same n ranks.

In increasing order, n−1 entries remain pending at every notification.
Ordinary insertion takes n(n−1) comparisons and n² cells.
The new route makes n−1 front comparisons and n cap tests,
pushes n cells and reverses n. At 513 this costs 1,025 + 513 +
1,026 before the extra allowances of 514 + 513 + 1,026 + 1.
The total is 4,618 against 525,825 for ordinary insertion,
excluding common work. In decreasing order at 513 the second
notification must enter before the first one. It forces reversal
and copies the 511 remaining front cells. Subsequent insertions
still cross the remaining first-layer ranks. Even the comparisons
alone rise from 131,840 to 132,352.

In the ninth row the inputs swap. Both buckets activate, but the
first layer keeps its measures, so there are no later visits.
The final four rows use the original and patched 513-gate chain
with 1,026 operand arcs. First change just x, then both inputs
from each saved version. With only x changed, the merged start
reverses 512 or 511 ranks respectively. With both inputs changed,
the second bucket contributes one or two entries and the merge
uses 512 comparisons in either case. Both routes pay these initial charges and enumerate the same
later entries, 511 for the patched x-only case and 512 in each
of the other three chain cases.
When both change, all 512 notifications find a duplicate at the
head. Neither route allocates a later queue cell. The new route
still pays to read the initial bound. Prefer the list on this
workload. Delaying the tail earns its cost on long runs of new
maxima behind a substantial queue. It gives no general linear
bound for a sparse graph.
