# Read the core between two displacements

On the 512-letter offsets example at 4,096 pairs, retaining three
trees and applying their actions in order costs 97,393 logical units.
A [local origin](anchored-toggles.md) at each node costs 144,691.
One whole entry tree costs 182,016. At four pairs the whole entry
tree wins. Cancellation then shrinks the lists so much that saving
translations does little.

## Leave two joins unevaluated

[Split the initial word](../../Examples/ToggleMargins.lean) just
before its first advance and just after its last. With no advance,
put the entire word on the left. Build the usual ordered tree of
[entry masks](odd-toggles.md) in each interval. An interval containing
only keeps and resets has no toggles by induction on its representation.
For displacement d on the left, start the core at position i−d
modulo the pair count and use the original bit. Subtract the right
displacement from the resulting position. This gives the full final
state even when the two displacements change together.

Keep both cuts fixed. A substitution uses the first two sizes to
choose the local position. The three represented words still concatenate
to the edited input because setting an element distributes across a
known split. The unchanged pieces retain their proofs. This invariant
iterates through arbitrary histories and the action law composes
the three reads from any start. Even the concrete middle tree stays
equal on each exterior edit.

The displacement formula still works whenever both exterior lists
are empty. It fails if a new advance has an uncancelled effect there.
For five pairs, change keep, advance, reset to advance, advance, reset.
From position and bit zero the two toggles cancel. Ignoring the new
left toggle returns bit one. The general reader simply tests each
of the three lists at its own input. The cuts need no adjustment,
although they may cease to save work.

## How much does the split save?

Start at zero. Use K for 128 keeps and A for 64 advance-reset pairs.
Offsets uses KAKK with the second and penultimate letters set to reset.
Mirror uses KKAK with the same two resets. Reverse reads the offsets
input backwards. On each, perform 64 rounds of setting first and last
to reset then restoring them in that order. New alternates advance
and keep at zero on offsets. Inside alternates reset and advance at
index 192 on offsets. Blank alternates advance and keep at index 32
on K. Use 32 rounds for each alternating case. Corner uses the edit
above. Prices include preparation and reporting after preparation
and every edit. Rejoined uses the same three trees but actually builds
the two joins, associating to the right. The last two columns count
fresh list cells including intermediates in rejoined and separate order.

| Case and pairs | Entry | Exit | Local | Pinned | Rejoined | Separate | Joined cells | Separate cells |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| offsets 4 | 40064 | 46526 | 93555 | 70003 | 45132 | 46412 | 421 | 421 |
| mirror 4 | 40064 | 46526 | 93555 | 70003 | 45132 | 46412 | 421 | 421 |
| reverse 4 | 40880 | 45838 | 93555 | 70003 | 43596 | 44876 | 421 | 421 |
| new 4 | 17152 | 20926 | 38195 | 32659 | 19916 | 20492 | 453 | 453 |
| inside 4 | 22880 | 24094 | 43379 | 37683 | 27500 | 27148 | 1669 | 1605 |
| blank 4 | 8320 | 9470 | 19379 | 14771 | 9762 | 10338 | 32 | 32 |
| corner 4 | 81 | 109 | 153 | 141 | 105 | 116 | 2 | 2 |
| offsets 4096 | 182016 | 311742 | 144691 | 166195 | 277041 | 97393 | 33660 | 764 |
| mirror 4096 | 272128 | 205246 | 144691 | 211251 | 277041 | 97393 | 33660 | 764 |
| reverse 4096 | 272832 | 204345 | 144691 | 211251 | 275505 | 95857 | 33660 | 764 |
| new 4096 | 71168 | 83934 | 68979 | 57171 | 73777 | 34609 | 9148 | 796 |
| inside 4096 | 136128 | 154334 | 111411 | 105875 | 139857 | 94449 | 20988 | 12732 |
| blank 4096 | 8320 | 9470 | 19379 | 14771 | 9762 | 10338 | 32 | 32 |
| corner 4096 | 81 | 109 | 153 | 141 | 105 | 116 | 2 | 2 |

On offsets at 4,096 pairs the separate trees allocate 764 cells at
setup and none during edits. The rejoined variant translates 64
entries at the outer join after every edit, allocating 32,768 edit
cells. Both visit 16,448 entries during reporting. Thus the change
in tree shape alone fails to explain the saving. New can increase
reporting work since the left and core tests no longer share a
lookup. Inside incurs 11,968 edit allocations even with separate
trees. Choose separate reads when the large interior list stays
stable under frequent exterior edits and the final state suffices.
Clients needing a single canonical mask would still have to combine
the lists.

## Accounting

Use the [local comparison prices](anchored-toggles.md#comparing-layouts)
including the zero-shift shortcut for all entry trees. Count a test
per join and omit eleven work units and two cells per avoided entry.
Use the [same path and action costs](odd-toggles.md#charges-and-space)
inside each piece. For initial lengths l, m and h in order, both
split variants also pay the following once.

* Allow 2l+2 and 2h+2 for two searches with a read and equality
  test per letter, including a final allowance even on exhaustion.
* Drop l, count the remaining m+h, reverse that remainder for
  2(m+h) and subtract once to get the middle length.
* Take l and m with a read and write per letter, drop m and
  store three pointers. The temporary lists use l+2m+h cells
  in total, excluded from the toggle cell columns.

Charge the usual setup on all three pieces including empty trees.
Rejoining adds two nodes at seven each for record, layout and
composition, plus list work including the shift tests. It removes
two reports at eight each. Each replacement pays four at the leaf
and eleven per path join before list work. Separate trees add 2,
5 or 6 for routing (size and test at each cut reached, subtraction
on passing it) and three for the new pointers. Each report costs
eight per root plus three per list entry visited. The totals price
one update per edit. The [driver](../../Examples/MarginWork.lean)
also reconstructs paths for counting and checks results by scanning
the word. Neither operation is needed by the measured service.

Retaining all snapshots keeps three pointers per separate version,
one for a joined version, plus the initial trees and a leaf and
one action record per replacement join on every changed path.
Each record has a displacement and a list head. List allocations
bound retained cells from above since tails can be shared and
temporary cells can die. Rejoining also retains the two extra
initial nodes. Both variants allow practice runs from the original
snapshot. Prices concern logical operations on in-range edits.

## Replay

```sh
direnv exec . lake build Examples.MarginWork
printf 'import Examples.MarginWork\n#eval Examples.Border.display\n' | direnv exec . lake env lean --stdin
```

Read seven cases at each size. The first four vectors follow
[the earlier driver](anchored-toggles.md#replay). The fifth gives
initial lengths, discovery cost, setup and edit cell counts, core
edits, routing with pointer writes, path joins, report visits and
total for separate trees. The sixth gives initial and cumulative
cell counts, path joins, visits and total for rejoining.
