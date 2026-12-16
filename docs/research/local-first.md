# First events inside edited diagnostic trees

The [absolute root hint](visibility-hints.md) answers the common first
question cheaply. It can keep retrying the same hidden key or fall behind
the cursor. Try a relative event per node instead. For a stable environment
and many hidden events, prepare those events with visibility already applied.
If bindings change often, keep the [sorted support](balanced-support.md)
or a raw first event and check the environment on demand.

## Which subtrees can answer?

[LocalFirst](../../Applications/Incremental/LocalFirst.lean) splits visibility
into two predicates whose conjunction equals the desired test at every key.
At preparation keep the first event passing the first predicate, relative to
the subtree origin. A join takes the left event if present, otherwise shifts
the right by the left byte width. This is a monoid even for uninhabited key
types. The summary lemma ties its event to a scan from cursor zero and its
width to the bytes consumed. Repeated keys need no tie breaking by key order.

A subtree ending at or before the cursor is past it, since every row has
positive width and events occur at row starts. An absent event excludes all
hits even in a partial subtree. A present event at or beyond the cursor that
passes the remaining predicate is the answer, even when the cursor cuts the
subtree. If it is too early or hidden, descend left first, advancing the
origin for the right child. A later occurrence can still answer.

`query_eq` proves this for any represented segment. `history` covers point
replacement, appending a prepared list by one join, and arbitrary changes
to the visibility function. Raw annotations keep every key and use the
whole predicate on demand. Filtered annotations keep visible keys and
refresh the whole tree on every binding edit. Both give the same byte
position and key as scanning the changed rows, before rendering, for any
origin and cursor. The theorem applies separately to every saved prefix.
Changing the origin needs no rewrite. Successive appends may skew the tree.

## Logical costs

[StyleFirsts](../../Examples/StyleFirsts.lean) checks both against the scan,
sorted support search and its absolute root shortcut on the same shapes.
It retains a previous snapshot in a separate example. Count one optional
relative pair per branch instead of the support list. A support leaf
stores a byte width and an optional key. Both local policies store
the width, an optional event with offset zero and one extra row field
per leaf. The row may share storage with the caller. Refresh needs it
to recover previously hidden keys. Sorted support has one list per branch
with c entries in total, possibly sharing tails. The root variant adds
one absolute option. These are logical fields in one version. Retaining
multiple versions may retain copied paths or entire refreshed trees.

Use common preclassified rows. Charge d newly built leaves and branches
including initial setup, plus two additions for row count and width per
join j. Sorted support adds two units per merge comparison m for the test
and copied cell. Local summaries add two per join for left presence and
up to one shift, a uniform allowance even when no shift occurs. For an
environment rebuild of a leaves and b branches charge 2a + 5b for revisiting
and weighting each row and reconstructing the branches with their additions
and event allowance. The filtered variant also pays for all visibility
tests on new and refreshed rows. The absolute hint pays for a search from
the beginning plus one stored option at setup and after every text or
origin change. No policy gets a free environment index.

Query prices sum visited nodes, key tests, environment entries compared,
fallback checks on missing names, byte additions and cursor comparisons.
The absolute shortcut pays one option test, a cursor comparison if present
and a visibility probe when eligible, then ordinary search on failure.
Exclude constant true calls from both key tests and environment
probes throughout, including absolute preparation, raw weighting and
filtered queries. This convention matters. Charging each such call
one unit on the first query would raise absolute from 420 to 427,
raw from 386 to 450 and filtered from 512 to 513. Sorted stays at
429, beating raw under that convention. Counters describe
the corresponding search paths, excluding instrumentation, cross-checks,
common edit routing, list preparation, parsing, rendering, allocation and
machine costs. Each repeated question pays again. No wall time is inferred.

## Replay

```sh
direnv exec . lake build Examples.StyleFirsts
printf 'import Examples.StyleFirsts\n#eval StyleRepair.TextEdit.Names.Relative.Firsts.display\n' | direnv exec . lake env lean --stdin
```

Each row starts with questions, final b and c, cumulative d, j and m,
absolute preparation, filtered rebuilds and filtered visibility work.
Next come four query bills in order of sorted, absolute, raw and filtered,
then node visits, tests and binding comparisons for sorted and raw, ending
with filtered visits. Totals below add the preparation and edit bills
described above to the corresponding query bills.

```text
[1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1]
[8, 3, 0, 7, 3, 0, 5, 0, 0, 144, 8, 24, 24, 40, 0, 0, 8, 0, 0, 8]
[1, 63, 69, 127, 63, 68, 27, 0, 128, 40, 4, 7, 5, 7, 7, 0, 1, 1, 0, 1]
[1, 63, 69, 127, 63, 68, 27, 0, 128, 42, 44, 16, 14, 8, 6, 0, 3, 1, 0, 3]
[32, 63, 69, 127, 63, 68, 27, 0, 128, 1344, 1408, 512, 448, 256, 192, 0, 96, 32, 0, 96]
[1, 63, 69, 127, 63, 68, 27, 0, 129, 87, 91, 761, 5, 13, 13, 13, 127, 127, 127, 1]
[32, 63, 69, 127, 63, 68, 27, 0, 129, 2784, 2912, 24352, 160, 416, 416, 416, 4064, 4064, 4064, 32]
[32, 63, 69, 127, 63, 68, 27, 0, 129, 2048, 2112, 21120, 96, 416, 160, 192, 3616, 3328, 3360, 32]
[48, 65, 80, 138, 71, 79, 112, 914, 401, 1944, 1688, 944, 728, 368, 264, 80, 184, 48, 8, 160]
[16, 63, 69, 127, 63, 68, 27, 7088, 2184, 1016, 760, 6144, 80, 160, 160, 104, 1024, 1024, 1016, 16]
[1, 0, 0, 0, 0, 0, 4, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1]
```

After empty input and four eventless rows, use 63 uses of z followed by
one use of a at origin 2. Cursor 130 starts at the right half. Binding z
hides its events, regardless of the bound value. The mixed history takes
eight questions at each stage, starting at cursor 130, replacing row 32
with a use of α, shifting the origin to 11, appending uses of z and a,
hiding z and restoring it. The next history alternates hiding and restoring
z before each question. Finally assign row zero in the empty tree.
No new leaf is weighted, but the absolute policy rebuilds its hint
on every assignment attempt.

| Workload | Sorted | Absolute | Raw | Filtered |
| --- | ---: | ---: | ---: | ---: |
| Empty | 1 | 3 | 1 | 1 |
| No events ×8 | 157 | 26 | 43 | 43 |
| First | 429 | 420 | 386 | 512 |
| Half | 431 | 460 | 395 | 521 |
| Half ×32 | 1733 | 1824 | 891 | 955 |
| Hidden z | 476 | 507 | 1140 | 513 |
| Hidden z ×32 | 3173 | 3328 | 24731 | 668 |
| Both hidden, cursor 40 ×32 | 2437 | 2528 | 21499 | 604 |
| Mixed | 2382 | 2238 | 1366 | 2465 |
| Alternating ×16 | 1405 | 1176 | 6523 | 9731 |
| Empty assignment | 1 | 5 | 1 | 1 |

At the halfway cursor, a raw hit in the right subtree can finish the
search. When z is hidden, the raw query visits all 127 nodes and repeats
the failed lookup. Filtering removes that traversal, but already loses
to sorted support for a single such question. At origin 2 with z hidden,
the sorted tree costs 389 to prepare and 87 per question. The filtered
tree costs 508 to prepare and 5 per question. The second question
repays the extra 119 units, giving 518 against 563. With alternating
bindings the refresh alone costs 7,088. The choice depends on how many questions
share visibility and where the first eligible event falls.
