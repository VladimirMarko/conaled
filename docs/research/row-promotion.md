# Which adjacency rows should get an index?

Start with lists. Pay attention to long searches and build an index
for a row after enough of them. On 496 rotating assignments to a star
this costs 59,062 against 68,187 for first-match lists and 62,745
for an index on every row. Only the high-degree outgoing row
switches. With the edges reversed only the incoming row switches,
even though every assignment preserves reachability.

This rule works best for sustained churn in a few long rows.
It can lose to both alternatives. Repeated requests to insert
an already present neighbor near the back trigger promotion. If
further requests all hit the front, the list would have taken
one test each time. The index needs at least a tag and membership
read. The excess grows without bound in absolute units. On the switch
workload below, each extra front request adds 83 to the adaptive
price and 72 to first-match lists. The outgoing row pays four
instead of one and the one-element incoming list pays nine
instead of one.

## What triggers a conversion?

Keep the [two ordered graph directions](graph-rows.md) with a fixed
source and linked discovery tree. The [adaptive updater](../../Applications/Incremental/Reach/Promotion.lean)
starts from the same list directory. Require distinct neighbors per
row in both directions, the premise for first-match removal.
The original updater also accepts rows with repetitions. For such
inputs keep that route until the premise is established. Every
history here starts with ordinary edge assignments from empty and
the replay checks both directions for distinctness. The tariff
assumes that premise at entry. Validating an untrusted graph separately
would add work.

Use the existing adjacency variant for list rows and keep one credit
slot per row. A list search skips d entries before a match, or the
entire row on a miss. Add max(0,d−10) to its credit. The first-match
list costs at least d, and a fixed indexed edit costs at most ten.
Credit therefore measures part of the potential saving on deep searches.
Cheap intervening edits leave it intact, even if an index would have
cost more. The credit is evidence of past work, with no forecast of
future savings.

Promote after applying the edit that brings credit to at least
12n+4 for n vertices. A row of degree k has k ≤ n, so the
conversion allowance 3n+4+9k fits in this much credit.
`converted` and `amortized` prove the trigger and this inequality.
Credit starts at zero, increases only while a list is retained,
and freezes upon conversion. Thus a row pays at most once and
its conversion allowance is bounded by past skipped entries.
This does not recover the tracking cost. A reversed ordering
of just the future requests can change the recommendation.

The list search shares its result with first-match insertion or
erasure and returns the depth alongside it. On removal the unvisited
tail can be reused. The row embedding preserves the exact order
across the switch. `Side.Agrees.act` applies separately to the
outgoing and incoming update. It preserves `Side.Funded` in both
directions. A row has an index exactly when its credit reaches or
exceeds the threshold. The existing indexed discovery and
reentry step accepts any mixture of list and indexed rows.
`advance` compares entire histories with linked discovery, including
the parent choices and both row orders. `history` gives every mark
by composition at any prefix. A fork at credit 147 with 12 vertices
checks two successors of the same version. Removing the last neighbor
reaches the threshold 148 and removing the first leaves a list.

## Prices

Use the same common cost and both fixed tariffs as the previous
comparison. In particular the common work includes constructing
the graph and its reverse, first discovery, linked tree maintenance,
visiting adjacency entries, reentry and publishing every mark.
All prices are logical allowances with unit arithmetic and vector
operations. They exclude physical sharing, stack allocation,
timings and checks against the references.

* For each adaptive row allow four units to fetch and tag the list,
  write it and initialize the counter. The threshold depends only on
  the fixed vertex count and is a parameter of this comparison.
* While using lists pay the first-match edit tariff plus eight and
  three per skipped entry. Allow a tag test, counter read and write,
  subtraction, addition, comparison and two result tests. Per skipped
  entry allow the depth increment and two tests on return. Pay the
  full conversion allowance when switching, using the new degree.
  Indexed edits then cost the fixed indexed tariff plus two for reading
  and rewriting the unchanged counter.
* Each adjacency traversal during repair pays one extra tag test on
  a list row or the ordinary indexed traversal premium of two plus
  degree. The rows visited are detached vertices for incoming edges
  and new arrivals after clearing for outgoing edges. This comparison
  reconstructs those sets and checks their counts against discovery.
* For the offline comparisons minimize separately per row, keeping
  its representation fixed for the entire history. First give this
  choice free. Then charge the mixed representation three units per
  list row for setup and one per edit or traversal of it. Indexed
  rows already include those tags. Neither pays to forecast.
* Keep 2n credits and 2n tagged rows. Each promoted row retains
  three vectors of n slots plus its head. The remaining rows keep
  their list cells. Conversion can retain the old list and the new
  vectors together. Older snapshots may keep either. A long search
  also retains its recursive path.

## Replay

Build and run the [comparison](../../Examples/PromotionWork.lean).

```sh
direnv exec . lake build Examples.PromotionWork
printf 'import Examples.PromotionWork\n#eval Examples.PromotionWork.display\n' | direnv exec . lake env lean --stdin
```

The first vector gives assignments, forward and reverse promotions,
tracking, conversion and extra traversal charges. The second gives
common work and totals for lists, full indexing, adaptive indexing,
free offline choice and tagged offline choice.

```text
core [29, 0, 0, 4379, 0, 58] [38625, 41293, 64788, 45986, 41063, 41339]
short [62, 1, 0, 2540, 379, 62] [7117, 10031, 15439, 11756, 8178, 8491]
rotate [496, 1, 0, 6880, 379, 496] [44875, 68187, 62745, 59062, 50710, 51891]
front [496, 1, 0, 7000, 379, 496] [44875, 53307, 62745, 58702, 50710, 51891]
reversed [496, 1, 0, 6880, 379, 496] [44875, 60747, 62745, 59062, 50710, 51891]
long [1488, 1, 0, 16800, 379, 1488] [131179, 201115, 170873, 167190, 147926, 151091]
incoming [496, 0, 1, 6880, 379, 0] [35265, 58577, 52143, 48956, 41100, 41785]
occupied [496, 1, 0, 7555, 379, 0] [36443, 44875, 45385, 46854, 38310, 38995]
promote [21, 1, 0, 2130, 379, 0] [3193, 3865, 10235, 6601, 3635, 3845]
switch [533, 1, 0, 7250, 379, 0] [39033, 40729, 48123, 49097, 40729, 41733]
hot [360, 1, 0, 6663, 370, 0] [26893, 32833, 35291, 36100, 28343, 28892]
reads [856, 1, 0, 14599, 370, 23064] [375085, 382017, 439035, 416284, 382017, 399297]
```

Core, short, rotate, front, incoming and occupied reuse the previous
comparison. Reversed switches from rotating cuts to repeated front
cuts halfway through. Long uses 24 sweeps. Promote uses 21 redundant
deep inserts, and switch appends 512 requests at the front.

Hot attaches a 30-neighbor fan by one bridge and repeats 12 rounds
of redundant fan insertions. Reads appends 248 cuts and restorations
of the bridge. Each restoration revisits the indexed fan without
editing that row. The extra traversal bill alone reaches 23,064.
The ability to discard an index could help, but reconstructing the
ordered list and paying again for a later conversion would matter.
