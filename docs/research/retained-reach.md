# What reachability must remember

For [#1344](https://github.com/VladimirMarko/conaled/issues/1344), start
with the [least reachability](least-reachability.md) client. Given outgoing
lists and a fixed source s, `restart s g` returns the Boolean vector of
vertices reachable by finite paths, including s. The caller supplies no
cache or repair instructions. The [path specification](../../Applications/Incremental/Reach/Semantics.lean)
selects the least fixed point even on cycles. We observe all marks at
every prefix, including the empty one.

## Vary the permitted edits first

Let R(x) be the vertices reachable from x. For insertions alone, two
graphs give identical observations through **every** continuation iff
their tables T(x) = R(s) ∪ R(x) agree for each x. The source row is
today's answer. Outside that answer the extra information describes
paths between currently unreachable vertices. Once such a path enters
R(s) it cannot leave it.

The [calculation](../../Applications/Incremental/Reach/Insertion.lean)
splits a path after inserting u→v. Either it already existed, or its
first and last uses of the inserted edge give an old prefix to u and
an old suffix from v. Applying this argument from both s and x yields

    T'(x) = T(x) ∪ (if u ∈ T(x) then T(v) else ∅).

So reading and advancing factor through T. The converse is constructive
on adjacency lists. Insert s→x and run the ordinary client to read T(x).
`distinguish` searches in vertex order. A returned x gives a separating
insertion. Exhaustion certifies all future insertion replies agree.
The [three-vertex example](../../Examples/ReachRetention.lean) hiding
2→1 from source 0 requires the last row in this order. Witness length
one can still cost n pairs of installs and restarts, with up to n bits
compared per pair. A materialized table would take n² bits and a direct
row update can scan n² positions. This is an information result without
a minimal storage or optimal discovery claim.

Allow deletion and the two graphs 0→1→2→1 with and without the additional
edge 0→2 separate on removal of 0→1. Their insertion tables agree.
[Mixed assignments](../../Applications/Incremental/Reach/Distinctions.lean)
require all edge bits except loops and edges entering s. A known relevant
difference at u→v can be isolated by deleting all other incoming edges
of v and inserting s→u. Finding that difference is separate work.
Similarly, for an edge enabled at capacity two, capacities zero and one
agree under all absolute writes. An increment of one separates them
(`increments`). See also [independent coordinates](repair-calculation.md).

## A local proof can license skipping a traversal

Keep the actual adjacency lists and exact marks for mixed histories.
The [shortcut](../../Applications/Incremental/Reach/Shortcut.lean) first
installs each edit, even if no mark will change. On deletion of u→v,
either u was unreachable or a surviving s→v in the **new** graph supplies
a path independent of the deleted edge. Either condition suffices by
`unchanged_delete`. On failure to prove either, restart. A live predecessor
in the old marks alone could be supported by v itself. Removing the sole
entry to the cycle leaves all three old marks stationary under a round,
yet only 0 remains reachable.

Insertion uses the [existing stack](../../Applications/Incremental/Reach/Stack.lean).
Only the head of a bridge from live to unseen can seed growth. Marking on
push visits each newly reachable vertex once. The adjacency square
`edges_install` interprets the write. The shortcut law or
`Strategy.advance_eq` restores exact marks. `Shortcut.correct` packages
these obligations and full replacement delivery as stateful laws.
`Shortcut.replay` composes their history law with `restart_eq`, so every
prefix agrees with an ordinary run on the installed graph. The summary
proof determines the insertion equation. Choosing lists, stack order,
one-edge support search and fallback was manual. No compiler pass infers
this schedule.

## Reproduce and decide

From the configured development shell run

```sh
lake build Examples.ReachRetention
lake env lean -EhasSorry -j2 --stdin <<'LEAN'
import Examples.ReachRetention
#eval do
  match Examples.ReachRetention.report with
  | .ok rows => rows.forM IO.println
  | .error s => throw (IO.userError s)
LEAN
```

[Each replay](../../Examples/ReachRetention.lean) compares the installed
graph, marks and emitted replacement after each edit with separate
installation and fresh traversal. Whole mark histories also match a
synchronous bottom scan, a fresh stack and the stack that retains marks
only across insertions. From left to right the output lists give

* directory build, directory edits, delivery, number of mark changes
  across edits
* shortcut discovery reads, source row comparisons, successful skips,
  clears including initialization, vertices expanded, successor entries,
  seed tests
* branch per edit (0 insertion, 1 skip, 2 restart)
* totals for fresh stack, insertion reuse and shortcut respectively.

| History | Build | Edits | Delivery | Changed bits | Discovery | Skips | Fresh | Insert reuse | Shortcut |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Cycle, cut and reconnect | 12 | 15 | 36 | 4 | 6 | 2 | 163 | 135 | 113 |
| Fan, remove redundant cross edges | 299 | 224 | 480 | 0 | 133 | 14 | 2878 | 2878 | 1275 |
| Decline, remove source edges | 166 | 255 | 512 | 15 | 135 | 0 | 1989 | 1989 | 2124 |
| Indirect, remove sole second hops | 110 | 80 | 288 | 8 | 72 | 0 | 1261 | 1261 | 1333 |
| Bridge, duplicate and cut | 58 | 9 | 128 | 30 | 2 | 0 | 459 | 329 | 331 |

Use the [stack tariff](least-reachability.md). Build starts with n
empty rows. Each assignment pays two directory operations plus cells
examined and logical list cells constructed. Charge n per clear, one
per seed test, four per expansion and two per successor including
fallback and initial traversal. Shortcut discovery adds one tail mark
read per deletion and, for a live tail, one row read plus comparisons
through the first match or end. Every observation reads and delivers
all n bits (2n), including unchanged evidence. There is no witness log
or separate delta to maintain. Changed bits are diagnostic. Each route
owns one current graph with n heads and one cell per present edge.
Retaining marks across edits costs n bits for the reuse policies.
No historical versions are required. The test harness saves whole
histories, repeats transitions for accounting and compares results
outside the tariff. Physical vector copies, transient old and new data,
control flow and runtime overhead are outside these logical counts.

Use the shortcut when cheap direct support is common. Decline it on
the two sole-support deletion workloads. A source-tail check could
avoid the futile source-row search in the first, but the indirect
case deletes edges from vertex 1 and still pays for eight failed scans.
Use insertion reuse alone on the bridge example. These are decisions
for the stated histories and charges. The logical quotient does not
predict which implementation wins.
