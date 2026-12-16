# Choose a local origin for ordered toggles

A reset subtracts one from the position. An advance toggles
the bit at coordinate zero. Alongside the [entry](odd-toggles.md)
and [exit](outgoing.md) layouts, try measuring every toggle from
the first advance in its segment. Prefix and
suffix resets outside the advances may then move the reference
point or change the final displacement while leaving every stored
toggle in place.

## A mark survives cancellation

Reuse the [first event monoid](../../Applications/Incremental/LocalFirst.lean)
with a unit label. Count resets as width, record an advance at
offset zero in its leaf, and give a keep width zero with no event.
Multiplication adds widths and retains the earliest event, offsetting
a right event by the width on the left when needed. Project the
width and position modulo the positive pair count r to obtain the
displacement and origin. Use origin zero when there is no event.

For displacement d, origin o and strictly increasing toggle list X,
an initial position i leaves at i−d. Toggle exactly when i−o is in X.
To [join](../../Examples/AnchoredToggles.lean) two children with origins
a and b at parent origin c, translate the left list by a−c and the
right by d+b−c, taking d from the left. Cancel equal entries as in
the entry layout. Every zero shift returns its argument directly.
While two operands might need translating for an arbitrary static
layout, the dynamic rule keeps the coordinates of the child that
supplied the first event after accounting for the left displacement.

For example on five pairs, reset then advance has its origin at
the exit. Advance then reset uses the entry. Joining these words
leaves an interior origin one with displacement two and an empty list.
The two advances have cancelled. Keeping that origin is intentional.
Advance twice then reset then advance and the shorter reset then
advance have equal actions but different origins and lists.
Action alone cannot prove equality of these summaries.

Instead pair the whole mark with the translated entry mask. This
map is injective because the position is known and translating
back determines membership of every coordinate. Both components
respect multiplication and the empty word. The product monoid
therefore gives associativity and unit laws even for structural
equality. Projection to entry masks commutes with emission and
the ordered fold. The editable tree consequently has the fresh
transition at every start after arbitrary substitutions. Two
histories can still read the same initial version. For fixed
origins, `fixed_join` proves the same translation formula with
the three original marks, and `fixed_test` gives the same bit test.

## Comparing layouts

Start from the [input prices](odd-toggles.md#charges-and-space) for
the tree, leaf, combined move and final query. Each translated
entry costs eleven plus two if wrapped, with two cells plus one
if wrapped. Merging retains the suffix at exhaustion. For every
translation allow one test for zero and return the list itself
in that case. Apply this improvement also to both previous layouts.
For a nonempty word of length n with in-range edits and J
replacement joins, each original total changes
by n−1+J−11u, with u entries on zero translations. None can wrap.
Subtract 2u from cumulative allocations as well.

The local rule always tests two translations at a join. The
following additional charges use bounded integer fields. Count
the combined displacement against the common move budget. Use
raw reset counts through the tree and reduce only on demand.

* Allow two on a leaf for the presence flag and position slot.
* At a join allow seven for the offsets. Take two modular
  subtractions and one modular addition at two each, plus a read
  of the left move. Allow ten more for maintaining the mark and
  obtaining the offsets. Take a missing
  position as zero in its slot. Read both tagged
  positions, allow two tests and one addition for the selected
  position, two writes for the result and three reductions for
  the child and parent origins.
* Allow five per query for accessing the origin, obtaining the move
  modulo r and subtracting the origin from the input coordinate.
  Add three per list entry visited, stopping at equality.

A static layout starts with the same setup. Save each initial
origin. Keep using that coordinate at the same node even when its
first toggle moves or disappears. No leaf position changes since
every leaf starts at origin zero. On each replacement pay the
same two tests per join and the seven offset units, omitting the
ten selection units and two leaf units. The query keeps the same
allowance. The comparison reconstructs those lists from the dynamic
tree for measurement. The fixed join equation justifies pricing
direct operations on them, without moving them back and forth.

## Compare fixed and changing origins

The [driver](../../Examples/AnchorWork.lean) runs the previous
comparisons on the same examples, checks both the changing and reconstructed
fixed layouts against a fresh left fold after every edit and checks
the original snapshot again. The following pairs give total work and fresh list cells,
including setup and intermediate lists, at r = 4,096.

| Word | Entry | Exit | First advance | Pinned first advance |
| --- | ---: | ---: | ---: | ---: |
| Prefix | 24,883 / 2,688 | 15,729 / 960 | 23,558 / 640 | 32,198 / 2,688 |
| Suffix | 10,595 / 640 | 26,017 / 4,032 | 20,534 / 640 | 17,910 / 640 |
| Both | 61,427 / 8,640 | 70,449 / 11,904 | 71,430 / 7,616 | 74,118 / 8,640 |
| Lasting | 111,875 / 8,832 | 180,033 / 25,536 | 120,310 / 640 | 141,814 / 8,832 |
| Offsets | 182,016 / 17,152 | 311,742 / 50,304 | 144,691 / 640 | 166,195 / 8,832 |
| Moved | 81,075 / 13,568 | 91,249 / 18,032 | 90,838 / 13,536 | 88,390 / 13,568 |

Let K be 128 keeps and A be 64 repetitions of advance then
reset. Prefix and suffix are KA and AK with 16 reset and keep
cycles on the outer keep. Both uses KAAK with eight cycles of
setting first and last to reset then restoring them in the same
order. Middle uses KAKK. Lasting extends middle to 64 cycles.
Offsets starts lasting with extra resets at the second and
penultimate positions. Late pivot uses the prefix word with
advance in place of the inserted reset. Moved alternates reset
and advance on the first letter of AA. Retained puts two advances
before 126 keeps and A, then edits the first keep as in prefix.
Every run starts at zero.

Offsets keeps both boundary displacements nonzero without moving
an advance inside A. The local origin absorbs prefix movement and
ignores suffix movement. All 256 edits together allocate zero
additional list cells in this layout. Pinning also avoids the
suffix work but loses the moving prefix. Without those two extra
resets, entry often enjoys the zero shortcut and wins on lasting.
At r = 4 even offsets favors entry, with work 40,064 against
93,555. And on moved, changing the first event costs more than
pinning. Use the extra mark selectively. Each action holds a raw
count up to word length instead of a residue, a position slot of
the same width, presence flag and list head. Static edits need
only a displacement and head plus access to a fixed origin per
node. Saved roots can pin the earlier paths, including every
replaced leaf and ancestor. Neither strategy requires a separate
list length field. Measurements of list lengths and the fixed
layout reconstruction are outside the priced operations.

## Replay

```sh
direnv exec . lake build Examples.AnchorWork
printf 'import Examples.AnchorWork\n#eval Examples.Anchor.display\n' | direnv exec . lake env lean --stdin
```

Read nine rows in driver order at each of 4, 65 and 4,096 pairs.
The [first three vectors](outgoing.md#charges-and-replay) keep
their original prices before the zero shortcut. The fourth gives
setup and replacement cell allocations, root list visits, setup
and total work for local origins, the two avoided entry counts
u (entry then exit), then replacement allocations, visits and
total work for the pinned comparison. Both share setup including
the initial observation. For example the offsets entry price
at 4,096 becomes 179,201 + 511 + 2,304 with zero avoided entries.
