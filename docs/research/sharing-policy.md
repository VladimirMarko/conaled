# Choosing storage for finite reads

[Pivot and stencil measurements](finite-sharing.md) show how costly
repeated computation can become. They also show that tabulating every
stage for a single result can waste work. The [native lookup test](lookup-sharing.md)
found that a closure may rebuild a whole vector on each call. For
[#1342](https://github.com/VladimirMarko/conaled/issues/1342) we ask a
smaller decision question. Given **one row function** and a consumer
requesting a list of indices, how should the final answers be supplied?

## What the author supplies

* A pure total function on `Fin n`, or a read action with explicit
  state and failure. A certified replacement supplies the function and
  proves that every read returns the fixed value for its key and the
  original state. Reading a varying state without changing it would
  still fail the state independence requirement.
* Ordered requests with repetitions, or a prior bound on their number
  for planning before they arrive. The function and its environment are
  fixed during one batch. A later batch may change both.
* A row-production fee, a budget in auxiliary payload slots and an
  implementation of [function representation](../../Applications/Memoization/Representation.lean).
  The tariff assumes an eager flat table with one slot per result and
  constant charge per lookup. The [vector instance](../../Examples/FiniteSharing.lean)
  uses `Vector.ofFn` and `Vector.get`. An abstract finiteness proof would
  supply neither that enumeration nor its cost.

This is a library compiler for batch reads. The caller chooses the
boundary. The tool neither extracts requests from arbitrary source nor
optimizes internal stages. The elimination example reads one residual
after a pivot, with the pivot already given. Dynamic discovery of the
first nonzero row in a whole elimination would need additional work.

## Two calculations before execution

The [sparse implementation](../../Applications/Memoization/Batch.lean)
searches a newest-first list by decidable key equality. On a miss it
computes one value and prepends the pair. Hits leave the order unchanged.
Its projection replaces every cached value by unit. Running that
projection predicts the request count m, misses d and key comparisons p
without evaluating a row. `sparse_eq` proves **both** the ordered answers
and these exact counters, starting empty. The key projection uses the
same search and update order as the actual interpreter. Distinct keys
enter once because a hit never inserts and no key is removed.

[Selection](../../Applications/Memoization/Selection.lean) compares the
following logical prices for fee f. Pay one delivery per request and
three events per auxiliary slot for allocation, initialization and
retirement. Memo lookups pay one hit or miss test as well as each key
comparison. Each table read pays one lookup.

| Method | Row evaluations | Peak auxiliary payload | Execution price |
|---|---:|---:|---:|
| Direct | m | 0 | m + fm |
| Table | n | n | 2m + 3n + fn |
| Memo | d | 2d | 2m + 6d + fd + p |

The policy excludes methods above the target budget, then minimizes
execution price with ties favoring direct, then table, then memo.
`cheapest` proves feasibility and optimality among these three quotes.
`execute_eq` proves equality with mapping the function over the
requests for any choice, independently of pricing. The table branch
binds the representation before mapping. Only the lookup law is needed
for equality. Adjust the tariff before using a different layout.

With only a cap M, quote (M, M, M²). Each lookup can compare at most
the prior list length. `capped` proves conservative storage and price
bounds for every method when m ≤ M. The example `bounded_batch` combines
this with selection. The worst-case quotes can overstate even the
possible number of misses. They make a decision without evaluating the
consumer, with no promise it wins on a particular list. With no cap
and no list, keep the ordinary route.

Exact planning adds 2m + p + 3d + 3 for request visits, hit tests,
comparisons, temporary key slots and three quotes. Peak planning
payload is d keys. Cap planning pays three quotes and uses no key
slots. The budget governs **execution**, separately from compiler
workspace. If planning and execution run sequentially with storage
released between them, peak auxiliary payload across both phases is
the larger requirement. Input, source environment, common result list
(m values), fixed registers, recursion, list links, tags, allocator
overhead and temporary work inside a row are outside this slot model.
Ownership is local. Every batch retires all slots, including on unchanged
input. This charges full invalidation and forces fresh values on an
input change. It grants no cross-batch hits or historical snapshots.
The objective assumes equal prices per row, independent of the key.
The numerical quotes are formulas under these conventions. Lean does
not prove physical peak memory or the number of native invocations.

## The permission boundary

`compile` analyzes an available list only in the certified branch.
For arbitrary initial state, `compile_eq` preserves the ordered values
and final state or the first error. The status is extra information.
A missing proof leaves the original computation intact, even for a pure
read. A refutation requires a proof that no such global permission
exists. Both retain order and multiplicity. The controls check that
two calls to a counter yield successive values and advance twice.
Reusing the first result changes both observations. Another reader
succeeds on index zero but throws on one. Eagerly reading the entire
domain introduces an error for the singleton request [0]. These are
specific illegal rewrites. A global refutation need not rule out every
special case. The model has no divergence or external effects.

## Replay and decision

Run in the configured development shell.

```sh
lake build Examples.SharingPolicy
lake env lean -EhasSorry --stdin <<'LEAN'
import Examples.SharingPolicy
#eval do
  match Examples.SharingPolicy.report with
  | .ok rows => rows.forM IO.println
  | .error msg => throw (IO.userError msg)
LEAN
```

[The interpreted trials](../../Examples/SharingPolicy.lean) check all
ordered outputs against ordinary evaluation. They check memo counters,
budget and price comparisons and exercise certified compilation with
state 73. The cap trials choose from the bound before charging the
actual list. The exact planning invocation there is an off-path control.
The output shows (m,d,p), three actual execution prices, chosen method,
(preparation, execution slots, inclusive total) and the answer sum.
Prices of excluded methods are shown for comparison. The control runs
and reporting are outside the quotes.

Use width eight. Tariffs follow the [source trees](../../Examples/FiniteSharing.lean)
with a unit input read and unit binary operation. One composed pivot
update has four reads and three operations. Four stencil levels have
sixteen reads and fifteen additions. Treat each input function as a
leaf even when the test generates its value by arithmetic. The stencil
wraps at eight. Changing the seed from three to four changes every leaf.

| Requests | Budget | Direct | Table | Memo | Chosen | Planning | Total |
|---|---:|---:|---:|---:|---|---:|---:|
| Pivot, twice through all | 8 | 128 | 112 | 200 | Table | 123 | 235 |
| Stencil, one | 8 | 32 | 274 | 39 | Direct | 8 | 40 |
| Repeat one twelve times | 2 | 384 | 296 | 72 | Memo | 41 | 113 |
| Alternate two twelve reads | 4 | 384 | 296 | 114 | Memo | 49 | 163 |
| Same, changed input | 4 | 384 | 296 | 114 | Memo | 49 | 163 |
| Same requests, less space | 3 | 384 | 296 | 114 | Direct | 49 | 433 |
| Every index once | 8 | 256 | 288 | 340 | Direct | 71 | 327 |
| Twice through all | 8 | 512 | 304 | 392 | Table | 123 | 427 |
| Cap 16, actual 16 dense | 8 | 512 | 304 | 392 | Table | 3 | 307 |
| Cap 16, actual one | 8 | 32 | 274 | 39 | Table | 3 | 277 |
| Empty | 0 | 0 | 272 | 0 | Direct | 3 | 3 |

For the pivot, even the best execution saves only 16, so paying 123
to discover it loses against ordinary evaluation. For alternating
requests, the memo route still wins after planning. The changed batch
returns sum 1104 instead of 912 and pays again for both misses. With
three slots the second pair no longer fits. Use cheap supplied bounds
when they describe demand well, or bypass analysis for cheap one-off
reads. No unconditional materialization policy follows. The earlier
native trials measure different kernels. Native sharing for this
generic interpreter remains unverified.
