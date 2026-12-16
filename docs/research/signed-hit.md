# The first crossing can precede a fall

With contributions 5, −5, 0, 8 and target 5, stop after the first
entry. The first half totals zero. A search that skips it lands at
the end with sum 8. The [natural search](balanced-hit.md) relies
on every contribution being nonnegative.

## What the segment must answer

Fix start i between zero and the length n and any integer initial
sum a. A command sets an integer threshold or assigns an integer to
one legal vector position. Starting with a resident vector, return
the absolute stopping index and sum initially and after every command.
The [specification](../../Applications/Resources/PrefixPeak.lean)
uses the suffix from i and residual threshold t, the requested
threshold minus a. For k consumed entries the amount is the sum
of exactly the first k contributions. Either k exhausts the suffix
or the amount reaches t. Every strictly shorter prefix must fall
short. These conditions determine k and the amount uniquely. Add
i and a to recover the observable pair.

An incoming sum shifts all prefixes by the same amount. To skip a
segment, compare the residual threshold with the largest prefix
sum H, including the empty and full prefixes. To continue, subtract
the total S. Concatenating (S,H) and (T,K) gives

    (S + T, max(H, S + K)).

The identity (0,0) works because H ≥ 0 and H ≥ S. Addition and
maximum give associativity. `upper` bounds every prefix and
`attained` exhibits one at H. The earlier dip and a pair of zeroes
have identical total and different maxima. Conversely [5,−5] and
[5,−1] have equal maxima but different totals. Append 2 and ask for
6. Only the second reaches it.

A nonpositive residual stops immediately. For a positive residual
descend left if it is at most the left maximum. Attainment matters.
The left recursion might report exhaustion. Its last prefix then
has to reach the threshold, since no earlier prefix could have
attained the qualifying maximum. Equality stays left, including
before a plateau. Otherwise every left prefix falls short. Right
descent carries a positive residual since the left total is no
larger than that maximum. Add back the left length and total.
`seek_spec` proves minimality including the case where neither
side reaches the target.

## Which operations carry over?

The [devices](../../Applications/Resources/SignedHit.lean) retain the
vector and the last output. Both skip a search on an assignment
outside the old read interval. The proof only uses equality on the
visited positions. On any threshold request and on every assignment
inside that interval, one device rescans, the other uses its tree.
The tree always incorporates suffix edits even when today's output
can be reused. Starting at zero, [−2,5,0,8] reaches 3 after two
entries. Replacing the next zero by 4 leaves that answer intact.
Asking for 6 now returns index 3 and sum 7. A stale tree would
return index 4 and sum 11.

`history_spec` gives the independent prefix relation after every
mixed history. Both policies satisfy the stateful laws against a
fresh indexed scan, itself checked against that relation. With
m = n−i and L = 3⌈log₂ m⌉+1 (one at m = 0), `path_bounds` bounds
reconstruction by L nodes and a query by 8L+1 internal events for
a valid suffix tree.

Keep sharing the [ordered segment](ordered-recognition.md) for
construction, annotation, substitution and height. It already
accepts the new monoid. On natural inputs `nonnegative` identifies
H with S and `nat_seek` proves equality of steps and amounts for
both prepared searches on positive residuals. Keep the smaller
natural summaries there. A shared search would need both the skip
and continuation laws, plus a way to reuse a single read when
the two fields coincide. These two clients justify sharing the
segment operations. They give little reason to impose a second
field or an extra read on the natural client.

## Logical costs

Charge unit arithmetic, comparison and indexed access. Include
the initial answer, two fields per delivery and one write per edit
for all three strategies. Ignore record wiring, diagnostic counters,
loop and stack overhead, tree shape arithmetic, allocation details
and physical vector copies.
The signed scan uses residuals and reconstructs its result on return.
Its prices differ from the compiled natural loop.

* A search subtracts a and restores the two output offsets. A fresh
  scan pays one terminal guard plus six per step for the threshold
  test, indexed read, index advance, subtraction, step increment
  and addition to the returned amount. A retained stop adds two
  comparisons and one disjunction per assignment even on a short circuit. Bypassing a
  search avoids both its traversal and output arithmetic.
* As in [the natural tree](balanced-hit.md#accounting), preparation
  pays 2n+i to obtain the suffix and 3m + 3 max(1,m+j) for construction
  with j = max(m−1,0) joins. Now add two per leaf for a total and
  maximum. Pay eight per join for a size addition, four field reads,
  two additions and a maximum. This adds m+4j over the natural tree.
* On assignment the tree also pays a start test. In the suffix add
  four for offset, leaf visit, replacement and maximum, then 15 per
  ancestor. Eight are structural and seven combine summaries. This
  adds one at a changed leaf and four per ancestor over natural
  summaries. A threshold leaves the tree intact.
* Internal search pays one residual test. Positive residuals pay
  one at an empty node, two at a leaf, three per left turn for
  visiting, reading the maximum and comparing, or eight per right
  turn including the extra total read, subtraction, size and two
  additions. The natural search can reuse the total on a right turn.
  Its immediate stop also avoids the offset arithmetic charged here.
* Retain n contributions with constant extra fields for the stop.
  The tree adds m leaves, j joins and the same shape and temporary
  storage as the natural tree, with one more integer per nonempty
  node. A suffix assignment allocates a path. Integers may themselves
  need multiple machine words.

## Replay

Build [the driver](../../Examples/SignedHit.lean) and run

```sh
direnv exec . lake build Examples.SignedHit
printf 'import Examples.SignedHit\n#eval Examples.SignedHit.display\n' | direnv exec . lake env lean --stdin
```

Each row gives commands, skipped searches, rebuilt nodes, tree setup
before the first query, then full fresh, previous-stop and tree bills.
The driver also checks the entire vector and threshold after each
edit. These comparisons are outside the bill.

```text
dip [2, 0, 0, 73, 56, 56, 127]
short [2, 1, 3, 73, 62, 49, 153]
offset [3, 1, 0, 37, 63, 50, 84]
empty [2, 1, 0, 15, 20, 19, 36]
pair [2, 0, 0, 1333, 722, 722, 1468]
waves [32, 0, 0, 1333, 9032, 9032, 2878]
early [32, 0, 224, 1333, 6728, 6824, 5854]
late [32, 32, 224, 1333, 5576, 360, 4606]
now [32, 32, 224, 1333, 230, 198, 4571]
mixed [96, 32, 448, 1333, 21000, 15880, 10590]
```

Dip and short exercise the two hidden crossings above. Offset
uses a nonzero start and a negative initial sum. Empty starts at
the endpoint. The longer histories start with 32 copies of [3,−2],
threshold 16, index and sum zero except for now, whose sum is 16.
Pair asks for 34 then 16. Waves repeats the pair 16 times. Early
alternates −3 and 3 at index zero. Late and now alternate 11 and
−2 at index 61. Mixed repeats the late, threshold and early pairs
in that order.

One threshold pair leaves the tree behind by 746 units. Sixteen
pairs put it ahead by 6,154. Repeated late assignments leave the
previous stop far cheaper because maintaining a path buys no new
answers there. For the short suffixes and immediate stops the
extra tree does not pay either.
