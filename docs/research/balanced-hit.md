# Changing a stop threshold in a vector of contributions

Keep the [previous stop](edited-first-hit.md) for short scans and edits
past the read interval. If thresholds repeatedly cross a long prefix,
prepare local totals. On 64 ones, starting at zero with threshold 32,
one request for 64 leaves preparation unpaid. Returning to 32 puts the
tree ahead by 148 units. The result depends on how often the next
answer actually requires a search.

## Search and repair

Use the same full vector, start i, initial sum a, threshold and legal
assignments as before. The [index](../../Applications/Resources/BalancedHit.lean)
also stores a [balanced segment](ordered-recognition.md) on the suffix
starting at i. Each node summarizes a sequence by addition of naturals.
A search first tests the initial sum. Otherwise it needs a positive
residual t. Compare t with the left total L.

* At or below L search the left child, even on equality. Going right
  on equality could skip trailing zeroes on the left.
* Above L no prefix on the left can reach t, by nonnegativity. Search
  the right child for t−L, adding back the left size and total. This
  also returns the whole suffix on exhaustion.

At a leaf take one contribution. An empty tree contributes nothing.
`seek_spec` proves the bound on steps, exact prefix sum, stopping
condition and strict inequality at every earlier position. Only the
prefix exclusion needs monotonicity. A signed sequence could rise to
five and fall back to zero within the left child. The total alone
would then miss the first hit at five.

`correct` shifts back to absolute positions and the independent
`FirstHit` relation. Uniqueness identifies the observable pair with
the original program. A threshold change only asks a new question.
An assignment before i changes just the vector. Every other assignment
also replaces a leaf, even when the old stop still answers this request.
On [0,2,0,3], lowering the threshold from five to one moves the stop
to index two with sum two. Assigning seven to position two reuses that
answer. Asking for five again returns index three with sum nine.

`Ready` combines the previous-stop invariant with representation and
height. `repair_ok` reuses the old skip proof and the segment replacement
law. `indexed_history` applies the shared stateful laws to every prefix
of any mixed history. With m = n−i and H = 3⌈log₂ m⌉+1 (H = 1 at m = 0),
`path_bounds` bounds rebuilt nodes by H and query work by 7H+4 per
command. The remaining accounting below prices logical operations in
the executable comparison.

## Accounting

Use the [scan prices](edited-first-hit.md) for fresh and previous-stop
execution. Include the initial answer. The input vector is already
present. Each policy pays for every assignment or threshold write and
two fields per answer. Assume unit arithmetic and indexed access.
Ignore diagnostic counters, record wiring, loop overhead, physical
allocation and vector copying.

* Preparation pays 2n for reading the vector and making a list, i to
  drop the prefix, then the [segment setup](ordered-recognition.md)
  of 3m list visits and three events per node for temporary construction,
  annotation and final construction. With j = max(m−1,0), there are
  max(1,m+j) nodes. Add m leaf summaries and 4j for size addition,
  two total accesses and adding the totals. Shape arithmetic is excluded.
* A threshold costs one write. An assignment costs five for the vector
  write, the start test for replacement and the previous-stop guard
  (two comparisons and disjunction, charged even on short circuit).
  Within the suffix pay three for offset, leaf visit and replacement.
  The assigned value itself is the new leaf summary. Pay eleven per
  ancestor, eight structural events as in segment substitution and
  two total reads and an addition.
* Every search costs one initial test. If positive residual remains,
  pay three more for subtraction and restoring index and sum. Charge
  one for an empty node, two for visiting and reading a leaf, three
  per left turn for visit, total and comparison, and seven per right
  turn including subtraction, size access and two additions. A skipped
  search costs zero.
* In addition to n input slots and constant fields, retain m leaves
  with a value and its identical summary, j sizes and j internal totals,
  plus headers and child references. Setup also uses a temporary list
  and cursor tree. An assignment in the suffix copies one path and
  shares siblings. The other policies need no index. No wall time or
  machine word bound follows from these counts.

## Replay

From the repository root run the [driver](../../Examples/BalancedWork.lean).

```sh
direnv exec . lake build Examples.BalancedWork
printf 'import Examples.BalancedWork\n#eval Examples.BalancedWork.display\n' | direnv exec . lake env lean --stdin
```

Columns give n, i, a, commands, fresh and previous-stop reads, copied
nodes, tree preparation, edits including guards, searches including
initialization, then totals for fresh, previous-stop and tree.

```text
done [4, 4, 0, 2, 0, 0, 0, 15, 6, 10, 29, 25, 37]
tail [4, 0, 0, 3, 11, 9, 3, 57, 32, 52, 149, 125, 149]
offset [4, 1, 1, 4, 11, 10, 2, 44, 26, 69, 159, 148, 149]
short [64, 0, 0, 32, 49, 49, 0, 1017, 32, 856, 819, 819, 1971]
long [64, 0, 0, 32, 1568, 1568, 0, 1017, 32, 1516, 16009, 16009, 2631]
early [64, 0, 0, 32, 1040, 1040, 224, 1017, 2368, 1388, 10729, 10825, 4839]
last [64, 0, 0, 32, 1056, 1056, 224, 1017, 2368, 1452, 10889, 10985, 4903]
next [64, 0, 0, 32, 1056, 32, 224, 1017, 2368, 44, 10889, 521, 3495]
warm [64, 0, 0, 34, 1152, 128, 224, 1017, 2370, 136, 11869, 1501, 3593]
inactive [64, 0, 0, 32, 0, 0, 224, 1017, 2368, 1, 329, 201, 3452]
one [64, 0, 0, 2, 128, 128, 0, 1017, 2, 136, 1309, 1309, 1161]
two [64, 0, 0, 4, 224, 224, 0, 1017, 4, 228, 2289, 2289, 1259]
```

The first three cases use the four-element vector above. On 64 ones
`short` alternates thresholds one and two, `long` alternates 32 and 64.
`one` and `two` perform one and two complete long cycles. The initial
bill is 329 for either scan and 1,063 for preparation and search.
The first rise adds 650 versus 51. The return adds 330 versus 47.
Each later complete cycle saves another 882.

With threshold 32, alternate assignments of two and one at positions
0, 31 and 32. Both sides of the old stop cost the tree seven rebuilt
nodes per edit. At 32 the previous stop avoids every new scan. Even
warming up with a long cycle first leaves a loss of 2,092 for the tree.
At threshold zero with assignments at 63 no search follows any edit,
yet all the updates still maintain the index.

For a surcharge p per original vector read add p times the corresponding
reads column to each scan and pn to the tree. Cached totals are local.
In `warm` the comparison becomes 1,501+128p against 3,593+64p, so
the tree wins above 2,092/64. In `next` the cheaper scan reads only
32 entries and stays ahead.

If the same surcharge also applies to just the terminal value
returned by each descent, the three searches in `warm` raise
the count to 67 and the crossover to 2,092/61. This variant exempts
all summary reads made to choose a child or compute a join.

Charging every read of a leaf total changes the recommendation.
Preparation reads 64 such totals at the bottom joins. Each of the
32 assignments reads two more there. Each search compares a left
leaf total and returns the right leaf total. Including the original
64 vector reads, the tree pays for 64+64+64+6 = 198 reads. This
counts values only, excluding sizes and structural probes. The
previous-stop policy pays for 128 reads and stays cheaper for every
nonnegative surcharge.
