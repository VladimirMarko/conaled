# Cut one child from a discovery row

A high degree alone is a poor reason to index siblings. In the
[earlier star](child-index.md) a full filter inspects 31 children
on every cut. But after the first repair the victim is always first.
Stopping at the match costs less than maintaining sibling links.
Rotate the victim through the same children and sibling links win.

## What a child can name

Fix the source and retain the same graph, reverse rows, marks, parent
table and search templates as [the list design](child-index.md).
Replace the child lists with three persistent vectors. One gives the
first child of each parent. Each child has two slots identifying its
previous and next siblings. Each slot may be empty. A child belongs
to at most one row, so its own vertex number addresses its slots
even if it has many incoming graph edges.

On deletion first inspect the destination's recorded parent. Only
a match authorizes a splice. Read both neighbors. At the beginning
change the parent's head. Otherwise change the predecessor's next
slot. If a successor exists, change its previous slot. These writes
bypass the victim and preserve order. There is no search by key.

Discover the detached part using the old version. Clear its heads,
marks and parent entries. Pointer slots of detached vertices may
still contain old neighbors. No surviving chain reaches them. Record
new discovery links by prepending in the same order as before.
Each insertion overwrites both slots of the new child and updates
the old first child's predecessor when present.

The [pointer laws](../../Applications/Incremental/Reach/Siblings.lean)
make this argument precise. `Shows` gives the head and both directions
at every live occurrence. For a duplicate-free row, bypassing all
references to x gives the row with x filtered out. `adjacent` makes
these changes local to x's neighbors. `unlink_shows` uses the unique
owner premise to preserve all other rows. For additions, the finished
forest certifies that every inserted child was absent when it was
prepended. `record_shows` therefore handles a whole list of new links.

The [linked backend](../../Applications/Incremental/Reach/Linked.lean)
traverses a row directly with fuel n. Distinct children fit, so
`grow_eq` preserves the agenda, including the stack, after each row.
Then `run_eq` gives the same forest and ordered discovery links for
every fuel bound. Both backends share the same incoming boundary scan
and recovery from the surviving marks. `same_parents` proves exact
parent equality after every prefix. This matters because a different
parent can change the price of a later deletion even with identical
marks. `linked_laws` supplies the stateful interface and
`linked_history` recovers the least reachable set as a full mark
vector after arbitrary assignments, including redundant ones.

The [rank index](rank-users.md) lets a key identify the row
whose users must be visited. Here we get a stronger fact for free.
Each active child identifies exactly one membership. A user with
several dependencies can occur in several reverse rows and cannot
generally use just one slot pair. Sibling order follows insertion,
with no rank search or sorting.

## Controls and prices

Use [the earlier prices](child-index.md#prices-and-storage) for
setup, edge membership and changes in both graph directions,
discovery, restoration and publishing every mark. A parent test on
deletion costs two. Every output including the initial one costs
2n. These charges remain in all totals. Graph rows still use full
filtering. Only the child rows change.

* Full filtering a row with p children costs two vector accesses, p
  tests and p−1 copied entries. Erasing the first match at zero-based
  offset j costs two accesses, j+1 tests and j copies. The suffix
  is shared. `fastErase_eq` uses duplicate freedom to identify the
  resulting rows. This substitution leaves every later step intact.
* Reserve 2n extra slots at setup for the two directions, allowing
  independent initialization even when empty vectors share storage.
  A new link costs up to seven instead of four. Read the link and
  row head, write the new head and both child slots, test the old
  head and allow a predecessor store. Charge three extra for each
  new link, including those found at startup.
* Allow seven per splice for two reads, three tests and at most two
  writes. The test for the head and the optional predecessor update
  each inspect the previous pointer. Charge one extra per detached
  vertex and per child traversed for the final and continuing option
  tests. The next pointer probe replaces the child list entry read.
  Search fuel and loop control follow the existing convention.

The list backend stores n heads and a cell per marked nonsource
vertex. Sibling storage is 3n optional vertex slots regardless of
reachability. No child cells are allocated during repair. The
discovery and work lists remain. Vector writes describe logical
updates. Immutable earlier versions still answer earlier queries.
Retaining them can keep old cells and vectors live. Physical copies
of shared vectors, allocation overhead and elapsed time are outside
this comparison.

## Replay

Build [the driver](../../Examples/SiblingWork.lean) and replay the
same workloads as before with three additional sweeps.

```sh
direnv exec . lake build Examples.SiblingWork
printf 'import Examples.SiblingWork\n#eval Examples.SiblingWork.display\n' | direnv exec . lake env lean --stdin
```

The first list gives cuts, sum of parent row lengths, detached
vertices, traversed child entries and new links after setup.
The second gives the sibling setup premium, full filtering,
first-match erasure, extra online sibling costs excluding the
old removal, then total full, first-match and sibling bills.
The driver checks live pointers, parents, detachment order and
marks as well as the two row deletions. Reference runs and price
reconstruction are outside the bill.

```text
core [29, 464, 29, 0, 29] [154, 957, 957, 319, 41835, 41835, 41351]
rotate [62, 1922, 62, 0, 62] [157, 3906, 3906, 682, 21406, 21406, 18339]
other [31, 961, 31, 0, 31] [157, 1953, 1023, 341, 11486, 10556, 10031]
hidden [0, 0, 0, 0, 2] [64, 0, 0, 6, 553, 553, 623]
cycle [1, 1, 2, 1, 0] [16, 3, 3, 10, 189, 189, 212]
partial [1, 2, 3, 2, 2] [22, 5, 5, 18, 285, 285, 320]
all [1, 2, 3, 2, 3] [22, 5, 5, 21, 320, 320, 358]
repeat [4, 6, 7, 3, 4] [22, 16, 14, 50, 499, 497, 555]
large [1, 1, 31, 30, 0] [157, 3, 3, 68, 1909, 1909, 2131]
small [1, 1, 1, 0, 0] [157, 3, 3, 8, 1189, 1189, 1351]
miss [0, 0, 0, 0, 0] [157, 0, 0, 0, 1175, 1175, 1332]
dense [32, 32, 32, 0, 32] [157, 96, 96, 352, 36066, 36066, 36479]
outside [0, 0, 0, 0, 0] [157, 0, 0, 0, 5901, 5901, 6058]
sparse [32, 32, 32, 0, 32] [157, 96, 96, 352, 6541, 6541, 6954]
star [32, 992, 32, 0, 32] [157, 2016, 156, 352, 11806, 9946, 10299]
```

On the 32-vertex star, repeat the cut of 0→1 and its inverse
32 times. First-match erasure inspects the last child once and the
first child 31 times. It saves 353 against the sibling allowance.
In rotate, cut and restore each child from 1 through 31 in turn,
then repeat. Every cut now reaches the last child. Each pair saves
63−11 = 52 with siblings. The fourth pair covers the 157 setup
premium. The other sweep visits children from 31 down to 1 once. The first
match starts at the head and finishes at the tail.

For a cut and restoration with one detached vertex, one new
link in total and the victim at offset j, the online saving
over first-match erasure is 2j−8. At j = 4 this
ties before setup. This is a comparison of fixed implementations.
No policy tracks a degree threshold or pays for migration. For a
forecast consisting of these pairs, prefer sibling links only when
the sum of 2j−8 exceeds the setup premium. For other workloads
compare the first-match erasure column with the sum of that premium and
the extra online sibling costs.

The dense control cuts an external leaf with no surviving incoming
edge. Recovery on deletion does no expansion. Reattachment follows
on insertion. Only one child occupies the affected row. In contrast,
core uses all edges among vertices 0 through 30, including loops.
Cut 0→1 through 0→29 in order. Each deletion restores its victim
immediately through another parent. In all, recovery inspects
29 × 30 incoming entries and expands 29 vertices with 31 outgoing
edges each. Sibling links save 484 units despite the shared cost
of these scans. The difference between the controls comes from
cutting at the tail of a long child row instead of a singleton.
