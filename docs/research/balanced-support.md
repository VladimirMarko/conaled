# Balanced support for diagnostic queries

After 64 prepends, finding the last warning took 147 visits in the
[shared index](relative-positions.md). The balanced version took 19.
After 64 appends, the same comparison went the other way, from 3 to 25.
Both balanced trees had height 14, down from 74. The edits rebuilt
more branches in exchange for removing the long path.

## What survives a rotation?

The index keeps each row's byte width and optional key. A missing
key means silence. The key for an obsolete spelling is distinct from
all named keys. At a branch keep total width, row count and the keys
present below it. Search can skip a whole branch ending before the
cursor or exactly at it. When the branch starts at or after the cursor,
search can skip it if no stored key is visible. Otherwise try the
left child first. This is the [original search](../../Applications/Incremental/KeySupport.lean).
Sorting the summary does not change row order. With two visible
rows z then a, the first answer still names z.

The [join](../../Applications/Incremental/SupportJoin.lean) mirrors
the scalar algorithm. The only observations it needs to make a
decision are counts and child decompositions. It can therefore build
a new summary each time the original algorithm links children, even
in a double rotation. The theorem `image_join` says that joining
decorated trees gives the same tree as decorating the scalar join.
It follows each decision, including the orientation of the heavy
side. The existing scalar proof supplies balance and concatenation.
The correspondence also preserves join calls and internal copies,
including intermediate results. For a single join, `Exact.join_budget`
bounds the number of new branches by three times the call count.
The latter is at most one plus the difference between the larger
and smaller scalar ranks, where rank is the floor of log base two
of the cubed row count, with rank zero at zero. This is a bound on
one join. A cut can request a join at each retained sibling.
The executable choices are written twice. Changing one side can
break the proof. No change to scalar callers was needed.

The [index invariant](../../Applications/Incremental/SupportBalance.lean)
witnesses a balanced tree over the original rows. For cuts it is
convenient to give every scalar row width one. Erasing the index
recovers a balanced scalar tree containing the classified rows in
order. Erasure cannot restore an arbitrary comment from its byte
length. The witness ties those rows to the actual source. The height
of the erasure on n rows is at most three times the ceiling of log
base two of n, plus one for the last level, with the empty tree
counted as one. A search may visit both children of a branch.

The existing list invariant prescribes one merge order. To reuse its
search proof for a different order, construct a companion tree in
the proof with identical leaf events and widths. At each branch,
membership is the union of child memberships on both routes. Thus
testing whether any key is visible has the same truth value, even if
it takes a different number of predicate calls. Search agrees with
the ordered scan for every starting byte, cursor and visibility
predicate, including the returned key before rendering.

## From a byte patch to an index

The [comparison session](../../Examples/StyleRelative.lean) now keeps
two additional indexes on exactly the recognition window used by
the absolute lists, per-name gaps and unbalanced shared tree. On a
successful edit, keep the measured numbers of prefix and suffix rows
from the old index and build the new fragment with a temporary unit
layout. Two count descents stop at exact subtree boundaries. Each
joins only the siblings on the retained side. Join the fragment to
the suffix, then the prefix to that result. These cuts do not share
a descent. The editor can assemble the same rows in a different
shape, so reusing its paths directly would need a stronger invariant.
For example, in the checked four-row case the editor and the
sorted index initially split after two rows. Replace the second
name b by e. The editor still splits after two, but the sorted index
splits after one. Both balanced queries return e at byte 6. A shared
descent for two cuts in the index would have to use its own paths.
No old index is flattened to perform an update.

For two disjoint subtree replacements, [shared paths](../../Applications/Containers/Junction.lean)
save one layer application per common ancestor including the junction.
The [scan example](../../Examples/ScanJunction.lean) derives that
junction from addresses. Here a cut can instead retain a whole side
or drop one outright, as happens on appends. Internal joins may rotate.
The layer count alone cannot predict saved merges on these splices.

The same marker argument covers selection, revision, status and
recognized text for every finite history. Replacing a selected x by
itself loses the selection even though every warning may stay put.
Rejected edits keep the old indexes. Binding changes affect the
predicate at query time. A binding to false still hides a key.

## Replay

In the development shell run the [original cases](../../Examples/StyleRelativeCases.lean)
and [balanced trials](../../Examples/StyleBalanced.lean).

```sh
lake build Examples.StyleBalanced
lake env lean --stdin <<'LEAN'
import Examples.StyleBalanced
open StyleRepair.TextEdit.Names.Relative
#eval short
#eval exercise
LEAN
```

The short histories check every cursor through one byte past EOF
after each action prefix. The new trials compare raw pairs against a
scan and rendered results across all five indexes at selected cursors.
Deleting one of two occurrences must retain the name. Deleting the
second must remove it. Check the original and both later versions
under hidden and visible bindings.

## Cost of the keys

For the list control, retain the right list and filter the left
list by testing membership on the right. The comparison session
replays those membership tests to count them. The table counts
the logical tests once. For ordered summaries put the spelling
key first and sort the remaining keys by character. Compare the
two heads and emit the lesser, consuming both on equality. Each
three-way comparison emits one prefix cell, leaving the unused
tail intact. The proof bounds comparisons by the sum of input
lengths minus one with subtraction truncated at zero, and proves
strict ordering from strictly ordered children. Two nonempty
interleaved halves of 256 distinct keys attain 511 comparisons.
The equality filter uses 65,536. One repeated name takes one
comparison in either merge.

Here are key comparisons on 512 rows cycling through D different
names from A. The edit prepends x:é and LF at byte 2. The window
also contains the first old row. At D = 512, é already occurs.
Each balanced edit makes ten cut visits in total, builds two
leaves, makes 17 join calls including recursive calls and builds
17 branches including fragment assembly and temporary nodes.
A scalar fragment of two leaves and one branch is additional.
The initial unit layout has 512 leaves and 511 branches, as does
each initial annotation.

| D | Build list | Build sorted | Edit unbalanced list | Edit balanced list | Edit balanced sorted |
|---:|---:|---:|---:|---:|---:|
| 1 | 511 | 511 | 11 | 25 | 17 |
| 32 | 15,856 | 1,760 | 2,455 | 5,032 | 343 |
| 512 | 130,816 | 2,304 | 87,550 | 174,418 | 1,180 |

The unbalanced column and [gap comparisons](relative-positions.md#prepending-one-row)
use the same accepted edit. Gaps pay 131,672 duplicate comparisons
and 131,328 bucket comparisons on the diverse file. The old shared
route uses only ten new branches. Extra large merges during balanced
assembly more than offset the fewer split visits. With α, a genuinely
new name, the two balanced routes take 174,761 and 1,523 comparisons
respectively. The ordered merge can still visit a linear number of
keys at the root.

### Hiding and revealing names

Bind all 512 keys in ascending order and query at byte 2. Each
shared tree rejects its root after 512 tests and 131,328 binding
comparisons. Now expose just the first row's name by removing its
binding. On ascending rows both balanced trees follow ten nodes,
testing one key at each and making 5,110 binding comparisons.
Reverse the rows and expose just the new first row's name. The
list still gives those counts. Sorted summaries now try the
visible key last at each level. That takes 512 + 256 + … + 1 =
1,023 tests and 349,515 binding comparisons. The scan reads one
row and makes 511 binding comparisons. The gap directory checks
512 names with 131,327 binding comparisons and visits one span
node. Rebinding hides the event again without rebuilding summaries.
Environment modification itself and materializing a row list for
a scan are separate costs.

### Holding old versions

Fork from 512 occurrences of A. Apply all edits on one branch before
the next query, retaining the common root and checking it again.
The two balanced routes have the same shape and every merge is
between singleton key lists in these histories.

| 64 edits | Cut visits | Join calls | Fresh leaves | Fresh branches | First hit visits | Last hit visits |
|---|---:|---:|---:|---:|---:|---:|
| Prepend | 748 | 1,386 | 128 | 1,404 | 12 | 19 |
| Append | 128 | 792 | 64 | 746 | 10 | 25 |

Each branch construction costs one comparison here. Each final tree
holds 1,151 logical nodes and as many key entries. The old tree
holds 1,023 and still answers the last query at byte 2,046 in 19
visits. Total fresh nodes bound extra tree storage if the implementation
shares untouched subtrees, even retaining intermediate versions.
They include transient rotation results and exclude key lists, the
temporary scalar builds, rows and observer storage. Summing logical
sizes would repeatedly charge common subtrees.

Over the same 64 prepends, the unbalanced route built 327 nodes
including 128 leaves and made 199 key comparisons. The single gap
tree made 1,404 internal copies and 128 leaves, matching the balanced
counts in this case. Over the appends the unbalanced route built
128 nodes including 64 leaves and made 64 comparisons. The gap tree
made 2,086 internal copies and 128 leaves. It also replaced the
last retained span to cover the new boundary. The two runs paid
128 and 64 duplicate checks respectively, and 64 old bucket checks
each. These observations replay the cuts from the old version of
each accepted edit. Replaying to count costs is additional work.

Binding A hides all 576 occurrences with no index changes.
The scan checks 576 rows and bindings. At byte 2 the shared indexes
reject the root with one key test. At 2,302 the balanced indexes
still test just one key, but visit 19 nodes after prepends or 25
after appends. The pruning guard considers the summary only when
the cursor is at or before that subtree's start. Gaps consult the
binding once and skip all spans at either cursor. Unbinding A restores
the original first hit.

The gap index visits ten nodes at the last hit after prepends and
thirteen after appends. A scan checks 576 rows at either last hit.
Inserting into a comment between two events 64 times gives a
different cost. Across 510 silent rows and two named rows, the
balanced tree builds 1,472 branches yet makes only 64 comparisons.
The query from byte 6 visits 33 nodes to find the second hit at
1,090. The unbalanced index visits 23 and gaps visit two.

The replay prints the original query columns first, then the
balanced list and sorted counters. The root line gives the original
retained sizes, the balanced height and logical key entries,
and the work to construct this version. Construction work stays
on the root across a binding change or rejection. Only accepted
edits enter the cumulative counters. The controls line gives
unbalanced work, gap work, duplicate checks and old bucket checks.

The proofs cover answers, balance, single-join counts, ordering and the local bound
on the ordered merge. Whole-run counters describe logical work.
They give no timing or physical allocation guarantees. For rare
early reads, scan if the rows are available. For a hot name and
late cursors, gaps remain attractive. The balanced sorted index
limits height growth under repeated edits and avoids quadratic
merges with diverse keys. Check the cost of the visibility predicate
before adopting it. A separate experiment could ask whether keeping
the first event alongside ordered membership can reduce the cost
of successful searches without penalizing misses.
