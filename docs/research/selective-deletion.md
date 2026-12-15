# Which paths survive a deletion?

Retain a discovery tree when many deletions leave that tree intact.
Pay for reverse adjacency when cutting the tree repeatedly but retaining
a large dense region. On a sparse chain a single cut costs less with the
[original restart](least-reachability.md). These recommendations use the
logical prices below. All routes report the full Boolean vector after
initialization and every assignment, including repetitions. Every edge
has an independent present or absent bit. The source stays fixed.

## Maintain a witness

The [certificate](../../Applications/Incremental/Reach/Forest.lean) starts
at the source. A link adds a fresh child from a previously marked parent
along an actual edge. Keep marks, one optional parent per vertex and the
links in reverse discovery order. The order is auxiliary information.
Different histories can justify the same reachable set with different
trees. Every link strictly increases a rank bounded by the list length.
Following parents therefore terminates, even inside a cyclic graph.
Every mark has a finite path in the graph.

[Mark on push](../../Applications/Incremental/Reach/Discovery.lean) as
before and install the parent and link on that first successful push.
Forgetting the witness commutes with a push, expansion of a row and the
whole stack traversal. Thus the earlier termination, completeness and
frontier results still apply. On insertion keep all previous links,
test the tail, and grow from the head if needed. An insertion out of an
unreachable tail still updates adjacency. The hidden edge test later
makes that tail reachable.

Delete u→v. When u is not the recorded parent of v, all links survive.
Each old mark therefore remains reachable. By monotonicity deletion
cannot create a new mark. This handles an absent edge and every edge
into the source. The parent test alone suffices here. When that test
hits, one control runs a new discovery. The other route uses the
following procedure.

## Cut and restore

1. Read the links oldest first. Start with just the source. Keep a link
   if it survives the edit and its parent has survived. By induction on
   discovery the resulting B is exactly reachability in the old tree with
   the link removed. The potentially detached set D is the old marks
   minus B. All B vertices have surviving paths.
2. [Read incoming rows](../../Applications/Incremental/Reach/Crossing.lean)
   only for D. For each incoming edge from B, push its head if still
   unmarked, recording the parent. Test the tail against the fixed set B,
   even after some heads have been pushed. Each edge goes into the actual
   edited graph. Edges inside D alone cannot seed a cycle.
3. Drain the ordinary stack with link recording. After seeding, every
   successor of a vertex in B is marked. Indeed old closure and deletion
   put it among the old marks. If outside B the incoming pass saw that
   edge. Thus the old stack invariant holds, with newly marked vertices
   pending and intact vertices already closed.

For a vertex outside B, `crossing_iff` proves recovery equivalent to
having an edge from B into D followed by a path to that vertex. Use
the last crossing along a surviving source path. Conversely concatenate
the surviving parent path, the edge and the continuation. The
`selective_spec` count is exact. Pushing border vertices conserves the
sum of pending work and unmarked capacity. Each pop consumes one unit.
Consequently the number of expansions is the new reachable count minus
the size of B. The old marks alone give no such rooted certificate.

[Maintain both directions](../../Applications/Incremental/Reach/Guide.lean)
by reversing each command on the second directory. Initially transpose
the supplied outgoing lists with indexed accumulation. The linked
certificate and graph agree after every command, so the existing
stateful laws yield equality with the path answer after every prefix.
The starting graph need not be acyclic. No minimum distances or path
choices are observable.

[Checks](../../Examples/CutTree.lean) delete the sole entrance to a
cycle. They also cut 0→1 in a graph where 1→2→3 were discovery edges
and 0→4→2 is an alternative. Only 2 and 3 return. With 3→1 the same cut
detaches the same three vertices and all return. The row order matters
to this test. If 4 discovers 2 first, then 2 was never detached.
The checks assert the actual pre-cut links.

## Replay

In the [development shell](../../README.md#development-environment)
run `lake build Examples.CutWork` and pass this to `lake env lean --stdin`.

```lean
import Examples.CutWork
#eval Examples.CutWork.display
```

[The driver](../../Examples/CutWork.lean) checks both policies against
direct reachability at distances zero through two on all 512 three-vertex
graphs with source zero and every ordered pair of the 18 assignments.
The nine workload histories compare every observed vector with the
original stack. Counted work excludes this comparison, counter collection,
separate directory and traversal replays, observation logs and printing.

```text
paired histories 165888
hidden [0, 0, 0, 0, 0, 0, 0] [230, 134, 50, 85, 280, 315, 449]
cycle [1, 0, 2, 2, 0, 0, 0] [37, 49, 34, 92, 71, 85, 178]
partial [1, 1, 3, 3, 1, 2, 1] [46, 63, 64, 141, 110, 134, 250]
all [1, 1, 3, 4, 1, 3, 3] [49, 73, 74, 159, 123, 149, 281]
large [1, 0, 31, 30, 0, 0, 0] [256, 379, 260, 878, 516, 642, 1513]
small [1, 30, 1, 0, 0, 0, 0] [256, 379, 440, 758, 696, 882, 1393]
miss [0, 0, 0, 0, 0, 0, 0] [257, 380, 446, 318, 703, 575, 955]
dense [32, 960, 32, 0, 0, 0, 0] [24692, 8016, 68805, 16578, 93497, 96630, 49286]
outside [0, 0, 0, 0, 0, 0, 0] [4573, 664, 7423, 444, 11996, 5017, 5681]
```

The first list counts tree cuts, links copied, detached vertices, incoming
entries read, distinct border seeds, recovered vertices and successor
entries examined during restoration. The second gives common work,
reverse index work, original stack work, selective work excluding reverse,
then full totals for the original, restart on tree cut and selective.
Work on the forward graph and output is common to all three.

Use the [stack and directory tariff](least-reachability.md#replay-and-tariff)
including construction and 2n events to read and publish all n marks
per observation. Start from empty rows and insert base edges in order.
The following prices are logical allowances. Theorems concern marks,
witnesses and expansions. They do not measure primitive costs.

* For a new discovery, clear marks and parents (2n) and pay six per
  marked vertex for mark write, push, pop, row lookup, parent write and
  link construction. Omit the last two at the source. Directly mark the
  source. Charge two per outgoing entry as before for reading and testing.
  On insertion use the same expansion prices, without clearing, plus
  the original one or two seed tests. On deletion pay two for parent
  lookup and comparison. Only a tree cut triggers further work.
* For the selective policy initialize reverse rows at 4n + 8m for m
  initial entries. Enumerate and consume n indices, read n row heads
  and allocate n empty rows. For each entry read and build a reversed
  link, read and copy it on flattening, then read, probe, prepend and
  write during accumulation. Install each reversed edit at its own
  directory price. Swapping the fields is a projection.
* Pruning costs 2n + 1 to clear and mark the source. Allow four per old
  link for reading, parent test and two endpoint comparisons. Each
  retained link adds three for writing the mark, parent and link.
* Allow 5n to enumerate and consume every position, inspect both mark
  vectors and test detachment. Each detached vertex adds one reverse
  row lookup. Each incoming entry costs six for reading, pairing, reading
  and copying on flattening, consuming and testing the tail. If that
  succeeds, test the head. Charge border pushes with their later pops.
  Each recovery then pays the six events and successor visits above.

All strategies retain forward rows and marks. Both parent policies add
n optional parents and one link per reachable nonsource vertex. The
selective policy adds n reverse rows and one entry per edge. Building
the transpose can retain a temporary list of m pairs. Pruning can keep
the old and new vectors and a stack proportional to the discovery list.
The incoming pass can materialize every edge into D, possibly all m.
Marking on push bounds pending vertices by n. These are logical sizes.
Physical vector copies, recursion optimizations and peak bytes remain
unmeasured.

## When does it pay?

After the hidden insertion and the three small cut tests, large and small
cut the first and last edge of a 32-vertex chain respectively. Miss tries
to delete absent 30→1. With no repeated work to amortize preparation,
the original route wins both real cuts. The simple parent policy wins
the miss.

Dense alternately removes and restores 30→31 on top of a complete directed
graph on 0 through 30 including loops. Outside alternately inserts and
deletes 30→1 on the chain. Both run 32 pairs of commands. Each pair
repeats the same work. Dense keeps the full core and drops only the leaf.
Outside keeps the entire tree because the chord never discovers a vertex.

| Workload | Original setup + per pair | Restart on cut | Selective |
|---|---:|---:|---:|
| Dense | 19,513 + 2,312 | 19,606 + 2,407 | 27,430 + 683 |
| Outside | 412 + 362 | 505 + 141 | 881 + 150 |

Dense recovers the extra selective setup on the fifth pair. Outside,
the simpler witness already pays on the first pair and avoids reverse
maintenance forever. A fast bypass can justify keeping parents even if
pruning itself never pays. The next question is whether an index of
children can locate small cuts without scanning all the discovery links
once its own updates and the full output are charged.
