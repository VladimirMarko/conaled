# Locate the part of a discovery tree that falls away

An edge deletion can disconnect a leaf while leaving a thousand edges
between other reachable vertices. [Selective pruning](selective-deletion.md)
already avoids expanding those vertices. It still walks the discovery
links in order and tests every vertex for detachment. A child index
lets the search start at the cut. The parent can still have many
children and the client still receives every mark.

## Reuse the discovery algorithm twice

Keep current marks, one optional parent per vertex and a list of
children per vertex. Also keep forward and reverse rows of graph
edges. Fix a source. Assign arbitrary edges, including duplicates of
the current bit. At initialization and after each edit expose a full
mark vector. A vertex is marked exactly when it has a finite path
from the source.

The [tree argument](../../Applications/Incremental/Reach/Detached.lean)
uses an ordered list of discovery links only in the proof. The two
indexed directions must both describe exactly these links. Insertion
and deletion outside the tree follow the existing behavior. On a cut
of the recorded edge u→v, proceed as follows.

1. Discover from v along **child** rows. Collect v and the targets of
   newly discovered links into D. The list has no duplicates
   by `detached_nodup`. Keep an empty mark vector and an
   empty parent vector available as persistent templates so this
   search can start without filling two vectors for each cut.
2. Clear the mark, parent and child row of every vertex in D. Remove v
   from u's child list. Call the remaining mark set B.
3. Read incoming **graph** edges of vertices in D. From tails in the
   fixed B, push heads that are still unmarked and record their
   parents. Continue ordinary discovery on the forward graph.
4. Record just the new links in the child index. Insertion also
   uses this last step when a new region becomes reachable.

Why does this give the right B? By `Rooted.detached_iff` the vertices
below v are exactly the old marks without surviving tree paths. Any
old path to a lost mark must have used the deleted edge. In the other
direction, no surviving path can enter v. It is not the root and its
only incoming tree edge was removed. Induct along the descendant path
using uniqueness of each parent. A surviving path to a child would
need a surviving path to its parent. This also proves that clearing
the three fields and removing the one external link yields the same
marks, parent function and child relation as pruning. In particular
no obsolete child link can trigger a later cut.

The [incoming pass](../../Applications/Incremental/Reach/Crossing.lean)
uses only membership of the boundary edges. `recover_spec` generalizes
the previous proof to permit any order. Thus the new order can change
the chosen parents without changing the marks or number of expansions.
Every recovered path has a last crossing from B, then a continuation
within the detached part. Edges internal to a detached cycle cannot
seed discovery by themselves.

[NewLinks](../../Applications/Incremental/Reach/NewLinks.lean) shows
that supplying a missing suffix of links commutes with pushing,
entering and draining. Run with an empty log and prepend its new
entries to the appropriate child rows. The proof can still append the
surviving suffix to recover a complete certificate. No global sort or
copy of the suffix occurs. [Branch](../../Applications/Incremental/Reach/Branch.lean)
uses this law for both insertion and recovery. `branched_laws` gives
the stateful interface and `branched_history` gives equality with
independent paths after any prefix.

## A second cut

Start with the edges 0→1, 0→4, 1→2, 2→3, 4→2 and 3→1 in that insertion
order. The first tree reaches 2 through 1. Delete 0→1. Discovery enters
through 4→2 and follows 2→3→1. Now 1 has no children. Restore 0→1
and delete 3→1. The parent of 1 is again 0. The next cut of 0→1
must detach only 1. The [reparenting control](../../Examples/BranchWork.lean)
checks the child list and detached vertices directly. Checking marks
alone could hide excess work if 4→2 simply recovered 2 again.

## Replay

```sh
direnv exec . lake build Examples.BranchWork
printf 'import Examples.BranchWork\n#eval Examples.BranchWork.display\n' | direnv exec . lake env lean --stdin
```

The first list counts detached vertices, child arcs traversed, entries
of the cut parents' child lists, incoming entries read, vertices restored
during cuts and total new links installed on edits including insertions.
The second gives common work, reverse maintenance, extra setup for
children and templates, then totals for parent restart, selective pruning
and child indexing. The driver checks old and new answers on every
edit and compares child rows against parents, including duplicate tests.

```text
hidden [0, 0, 0, 0, 0, 2] [230, 134, 96, 315, 449, 553]
cycle [2, 1, 1, 2, 0, 0] [37, 49, 23, 85, 178, 189]
partial [3, 2, 2, 3, 2, 2] [46, 63, 31, 134, 250, 285]
all [3, 2, 2, 4, 3, 3] [49, 73, 31, 149, 281, 320]
repeat [7, 3, 6, 7, 4, 4] [104, 90, 31, 320, 565, 499]
large [31, 30, 1, 30, 0, 0] [256, 379, 220, 642, 1513, 1909]
small [1, 0, 1, 0, 0, 0] [256, 379, 220, 882, 1393, 1189]
miss [0, 0, 0, 0, 0, 0] [257, 380, 220, 575, 955, 1175]
dense [32, 0, 32, 0, 0, 32] [24692, 8016, 220, 96630, 49286, 36066]
outside [0, 0, 0, 0, 0, 0] [4573, 664, 220, 5017, 5681, 5901]
sparse [32, 0, 32, 0, 0, 32] [4477, 568, 220, 14969, 19761, 6541]
star [32, 0, 992, 0, 0, 32] [7822, 568, 220, 18314, 23106, 11806]
```

## Prices and storage

Use the [same logical prices](selective-deletion.md) for graph setup and
edits, insertion tests, parent tests and reverse rows. Full output still
costs 2n per observation. Initialize the child directory and two templates
for 3n. Each newly recorded link, including at initialization, adds four
to the six discovery events for its target. Read the link, probe the
parent's row, prepend and store. All strategies charge two per outgoing
edge inspected.

On a cut let d count detached vertices, h count child entries traversed
below the cut, and p be the former parent's number of children.

* Descend for 6d−2 + 2h. This includes recording a temporary parent and
  link except at the subtree root. Map the d−1 new links to vertices
  for two each, then prepend v.
* Wipe the three fields in three passes at 6d. Remove the head of
  the detached subtree from its old parent for two vector operations,
  p list tests and p−1 copied entries. Here a live parent lists a child
  exactly once. `Family.Good` requires duplicate-free rows. Discovery
  adds a link only for a newly marked vertex,
  and removal clears all links targeting D before reattachment.
* Consume D again and read reverse rows for 2d. Charge six per
  incoming entry and one more for every tail in B as before. For
  recovery use the same discovery and child installation prices as for
  insertion, including all outgoing probes.

The retained tree trades a global link list for n child row heads and
one child per marked nonsource vertex. It adds the two templates.
Temporary data include up to d new discovery records and work items,
the incoming list and a second log of recovery links. Previous vector
versions can remain live. Physical copying, allocation strategy, wall
time and recursive stack overhead are outside the model. Theorems
guarantee semantic recovery. The event totals are executable comparisons.

## Which cuts justify the index?

The first cases repeat [the earlier workloads](selective-deletion.md#when-does-it-pay),
with repeat adding the second cut above and finally deleting 4→2.
Sparse repeatedly removes and restores 30→31 on a 32-vertex chain.
Star does the same at 0→1 with 31 children of 0. Both use 32 pairs.
The cut parent contributes 32 entries in sparse and 992 in star.
Even this slower removal beats the two alternatives on star.

On the dense core the child setup adds 220 to selective setup.
It saves 420 per pair, so it beats selective pruning after one pair.
Against parent restart the comparison is 27,650 + 263 per pair
versus 19,606 + 2,407 per pair. The fourth pair repays setup.
On non-tree churn the parent test already avoids search and the
extra indexes lose. On a single early chain cut, descending all 31
lost vertices costs more than pruning and much more than restarting
at the isolated source. Prefer child indexing for repeated small cuts
when surviving paths would otherwise be expensive to rediscover.
