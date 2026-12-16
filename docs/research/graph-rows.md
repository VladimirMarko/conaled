# Put membership next to the graph links

Rotating through 31 star edges for 496 edits costs 62,745 with an
indexed graph against 68,187 with first-match lists, including setup.
Repeat the same number of edits at the front and first-match lists
cost only 53,307. The discovery tree and the number of changed edges
are identical in size. The distance to the deletion is decisive.

## Why the discovery tree is easier

A [discovery child](sibling-links.md) belongs to at most one row.
Its parent slot identifies that row and certifies membership before a
splice. A graph neighbor can occur in many rows in either orientation.
A deleted slot can also hold stale neighbors. Following those links
without a membership check could remove a different edge.

Give each [indexed row](../../Applications/Incremental/Reach/Adjacency.lean)
a head and three vectors indexed by neighbor, for membership, predecessor
and successor. Splice a present neighbor by redirecting both sides and
clearing membership. Add an absent neighbor at the head and overwrite
its slots. Either redundant assignment leaves the chain alone. The
membership vector is exact even when old links at absent positions are
stale. The proof reuses the ordered sibling chain invariant. During
setup build from right to left. If a key repeats, keep that entire row
as a list permanently, so even an initial graph with repeated entries
retains the old order and deletion still clears every copy.

The [graph device](../../Applications/Incremental/Reach/IndexedGraph.lean)
indexes the initial outgoing rows and their reverse after ordinary
discovery. It applies each assignment in both directions. Traversing
the outgoing links feeds the same agenda in the same order. Traversing
an incoming row emits the same ordered arcs for the boundary of a
detached subtree. Fuel n per indexed row suffices by distinctness.
List rows use their original traversals. Reusing detachment and entry
then preserves the entire linked tree and both represented row orders
after every prefix (`indexed_replay`). In particular later parent tests
see the same choices. `indexed_history` gives the complete least
reachability vector for every assignment history.

## Logical prices

Start with the [sibling tariff](sibling-links.md#controls-and-prices)
in all three routes. Construct the input by list insertion, build the
reverse by enumeration, discover from the source, initialize sibling
links and publish every mark. Keep the earlier traversal, parent
tests, detachment, incoming boundary checks, reentry and link charges.
Pay 2n for each full mark observation including setup. On each
assignment the common part also pays four outer row accesses to
read and write the outgoing and incoming rows. Extra charges apply
to each orientation independently.

* List insertion examines entries through the match, or all entries
  and one new cell if absent. Full deletion pays one test per entry
  and one cell per survivor. First-match deletion of a present edge
  pays for tests through the match and copies the preceding prefix.
  An unsuccessful first-match search pays only the tests, allowing
  reuse of the original list. First-match deletion is a comparison
  for duplicate-free rows. The replay checks its result against the
  full deletion in both directions at every deletion.
* For n vertices and m initial arcs reserve 2n(3n+4) units of setup
  for the two orientations, three initialized vectors per row, input
  and output row access, empty head and variant. Allow nine more per
  occurrence, 18m total, for source traversal, testing the builder
  result and membership, the head and its test, a possible predecessor
  store, two new links and the membership write. The new head rides
  in the return value. Only duplicate-free graphs enter the prices.
* An indexed assignment pays two per row for the variant test and
  membership read. Allow eight more on change. For a cut read both
  links, allow three option tests, two redirects and a membership
  store. For insertion this covers the old head and its test, a
  possible redirect, setting both links, the membership bit and new
  head. These are uniform allowances.
* On each graph row traversed during repair add a variant test and
  allow one final option test. Add one continuing test per entry.
  A pointer read replaces the list entry read. Row counts are the
  arrivals for the outgoing traversal and detached vertices for the
  incoming traversal. The original discovery uses the supplied lists.

Both list directions retain 2n heads and 2m cells for m current
arcs. Indexed graphs reserve 6n² slots and two rows of n heads and
tags. Unchanged vector versions may share storage. Fresh neighbor
updates write slots instead of building graph list cells. Temporary
input and reverse lists, recursion during row construction, discovery
stacks, boundary arc lists and retained old snapshots can also
consume space. The tariff counts logical vector accesses. Actual
array copying on persistent updates, stack allocation, arithmetic,
reference checks and wall time are outside it.

## Replay

Run the [driver](../../Examples/AdjacencyWork.lean).

```sh
direnv exec . lake build Examples.AdjacencyWork
printf 'import Examples.AdjacencyWork\n#eval Examples.AdjacencyWork.display\n' | direnv exec . lake env lean --stdin
```

The first vector gives edit count, initial arcs, new arrivals, outgoing
entries traversed, detached vertices and incoming entries traversed.
The second gives common work, forward and reverse list extras with
full deletion, combined first-match extras, index setup, indexed edit
and iteration extras, then total full, first-match and indexed costs.

```text
core [29, 961, 29, 899, 29, 870] [38625, 957, 1769, 2668, 23698, 580, 1885, 41351, 41293, 64788]
short [62, 31, 31, 0, 31, 0] [7117, 2852, 62, 2914, 6958, 1240, 124, 10031, 10031, 15439]
rotate [496, 31, 248, 0, 248, 0] [44875, 22816, 496, 23312, 6958, 9920, 992, 68187, 68187, 62745]
front [496, 31, 248, 0, 248, 0] [44875, 22816, 496, 8432, 6958, 9920, 992, 68187, 53307, 62745]
incoming [496, 31, 0, 0, 0, 0] [35265, 496, 22816, 23312, 6958, 9920, 0, 58577, 58577, 52143]
occupied [496, 31, 0, 0, 0, 0] [36443, 7936, 496, 8432, 6958, 1984, 0, 44875, 44875, 45385]
absent [496, 31, 0, 0, 0, 0] [36443, 30752, 0, 15376, 6958, 1984, 0, 67195, 51819, 45385]
hidden [2, 0, 2, 1, 0, 0] [619, 2, 2, 4, 6400, 40, 5, 623, 623, 7064]
reparent [5, 6, 4, 4, 7, 7] [533, 10, 12, 18, 298, 100, 33, 555, 551, 964]
```

The dense core reparents 29 vertices with 870 incoming entries.
Its short history cannot recover setup. On 32 vertices, short makes
one delete and restore pass over the 31 star leaves. Rotate repeats
that sweep eight times, always taking the last outgoing neighbor.
Front repeatedly takes the first instead. Incoming reverses the
edges of rotate. It deletes and restores existing non-tree edges
whose sources remain unreachable.
Occupied tries to add edges already present. Absent asks to remove
the missing self-loop at zero. Hidden opens access to a previously
unreachable edge. Reparent cuts four current tree edges. The
first cut makes vertex 3 the new parent of 1. The next cut removes
the edge from 3 to 1 after the edge from 0 to 1 has been restored.
A separate checked fork retains the original while
deleting and redundantly inserting the same edge, then restoring
the deletion and checking both ordered directions.

The incoming sweep wins even without discovery work. The occupied
case loses by 510 units, despite constant-time membership. A single
slot lookup does not repay quadratic setup on its own. On front,
first-match deletion is cheap but each insertion after deletion must
still establish absence. Compare both searches before indexing.
