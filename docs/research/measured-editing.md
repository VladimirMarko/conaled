# Bounding navigation after repeated row edits

On 64 prepends the [original row editor](reparse.md) ends with a
tree of height 65 for 66 rows. Rebuilding every eighth acceptance
reduces the final height to 8 and cumulative selection checks from
2,144 node visits to 504. But the same policy on 64 header edits
adds 1,016 node visits without improving a single selection check.
A useful bound on navigation can coexist with expensive updates.

## Two ways to restore the shape

The [measured sequence](../../Applications/Incremental/Repack.lean)
keeps its old leaves in order, including duplicates. A leaf stores
the row, width and first event. `cachedLeaves` gathers the leaves
onto an accumulator using only the tree constructors. It never
calls the layout on a retained item. New rows do need a fresh leaf
and width. Pair neighboring trees, carrying the odd one into the
next round. Empty input gives an empty root.

* **Direct bulk join** gathers left survivors, new leaves and right
  survivors in order and pairs them together. It never constructs
  the intermediate joined tree. It currently does this even on a
  successful header-only edit.
* **Periodic rebuilding** first uses the ordinary two joins around
  the freshly paired fragment and checks the selection. After an
  acceptance it gathers and pairs the entire result when the new
  revision is divisible by the chosen positive period or the new
  count is less than half the old count. Checking the two cached
  counts protects against a sharp drop between scheduled resets.
  Rejection never triggers a reset, even at a multiple of the period.

[The two implementations](../../Examples/StyleBalance.lean) use
the same recognition and mark transport. `always` proves equality of
the direct result to periodic rebuilding with period one, including
the exact tree. Their costs differ. `reshape_repack` proves equality
to the older packer which renders all lines to compute widths again.

Reordering two equal-width rows can preserve widths but change the
program. `bulk_eq` and `reshape_eq` identify the entire result with
pairing the exact ordered rows. `reshape_cut` preserves the root
summary and the in-range split seen by the caller, including both row
lists, the item and relative offset. It uses uniqueness of a covering
item, which also works with zero-width neighbors. `periodic_eq` gives
the same editor projection at a step. [`correct_of_update`](../../Examples/StyleReparse.lean)
lifts that equation through histories from a recognized source.
`Balance.correct` and `bulk_history` preserve revision, status,
the exact bytes, occurrence selection and current focused diagnostic
and block even after a scope change or a rejected edit.

## Worst-case bounds

Count the empty tree and a singleton as height 1. Write L(n) for
1 plus the ceiling of the base-two logarithm of n, taking L(0) = 1.
`height_build` proves height at most L(n). A round halves the number
of trees rounded up and adds at most one level. The proof checks the
fuel of `Index.merge` because its exhausted fallback is a right fold.
The cached count supplies the fuel on a reshape.

The [client bound](../../Examples/StyleBalanceCost.lean) applies after
every finite sequence from a fresh load. Let n be the **current** body
row count and P the positive reset period.

* Direct bulk height is at most L(n). Periodic height is at most
  L(n) + 3 times the remainder of the revision modulo P. Thus
  H = L(n) + 3(P − 1) bounds height independently of the largest
  file previously seen.
* `partition_cost` bounds both resulting heights by the input height.
  Each visited internal node copies at most one join on ascent.
  `paths` gives at most 2H visits and 2(H − 1) copies for both cuts,
  even counting discarded sides. A read visits at most H nodes.
  The same bounds with P = 1 apply to direct bulk via `bulk_history`.
* On acceptance to n′ rows the periodic role check uses the
  **temporary** tree, of height at most max(H, L(n′)) + 2. Its fresh
  fragment has at most n′ rows. With no reset, n ≤ 2n′ implies
  L(n) ≤ L(n′) + 1. The two joins account for the other two levels
  and the revision remainder advances by one. At a reset the paired
  tree again satisfies L(n′). Rejection preserves shape and revision.

These are worst-case path bounds. The scheduler uses no height scan.
A fixed P still incurs linear scans and joins every P successful
header edits on a stable file. Neither policy establishes logarithmic
total update cost, even amortized. The proof counts tree visits, not
the runtime stack of pairing lists or the bit cost of arithmetic.

## Repeated edits

The [trial](../../Examples/StyleBalanceCases.lean) starts with two
uses and prepends 64 times. The other two trials start with 64 uses.
They alternate replacement of the first and last opcode with a mark
at byte 66, or change just the binding with the mark at byte 128.
All 64 requests succeed in each trial. Loose uses the old joins.
P8 includes the shrink test. Direct re-pairs every result.

| Trial | Policy | Cut visits | Split copies | Role visits | Fresh leaves | Other joins | Gather visits | Final height |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Prepend | Loose | 382 | 126 | 2,144 | 128 | 128 | 0 | 65 |
| Prepend | P8 | 430 | 174 | 504 | 128 | 424 | 600 | 8 |
| Prepend | Direct | 784 | 528 | 258 | 128 | 2,144 | 4,160 | 8 |
| Distant | Loose | 402 | 146 | 575 | 64 | 64 | 0 | 9 |
| Distant | P8 | 528 | 272 | 568 | 64 | 568 | 1,016 | 7 |
| Distant | Direct | 896 | 640 | 448 | 64 | 4,032 | 8,064 | 7 |
| Header | Loose | 0 | 0 | 448 | 0 | 0 | 0 | 7 |
| Header | P8 | 0 | 0 | 448 | 0 | 504 | 1,016 | 7 |
| Header | Direct | 0 | 0 | 448 | 0 | 4,032 | 8,192 | 7 |

P8 resets eight times in each trial. Direct scans both surviving
trees, including an empty root when present. Loose and P8 build each
fragment, including the old stop row on a prepend. Each trial renders
256 endpoint bytes across both cuts. Recognition receives 384, 256
and 128 bytes respectively for prepends, distant edits and headers.
Those totals are independent of policy.

## Where the work goes

Setup on the two-row input builds two leaves and one join. On 64
uses it builds 64 leaves and 63 joins. Both pay for widths and one
selection search, two and seven visits respectively for the marked
inputs. Every split copy and other join creates one logical internal
node with one summary update. No rotations occur. Joining an empty
tree allocates no internal node. Pairing m positive leaves takes m
initial list cells and m − 1 pairing joins with one new list cell per
pair. The odd final singleton carries through. Count the traversal
for the new list length when building fresh rows, and the scans of
existing trees separately. The measurements use actual node counts.
Tree validity alone would allow redundant empty subtrees.

Holding only the latest version leaves 131 nodes after the prepends
and 127 after distant or header edits. Keeping all 65 roots can retain
older subtrees too. With logical reuse of surviving subtrees, setup
plus cumulative fresh leaves, split copies and other joins gives an
upper bound, for example 3 + 128 + 174 + 424 = 729 nodes for P8
prepends. Temporary trees and discarded sides can make the bound
loose. These counts exclude profiling itself, parser storage,
physical allocation, pointer identity and reclamation.

* **Large paste.** Prepending 64 rows in one edit to the pair gives
  65 new leaves. Direct scans two survivor roots and performs 65 joins.
  Period one first assembles and then rebuilds, scanning 131 nodes
  and performing 130 joins. Both yield height 8. P8 skips its reset
  and yields height 9. All three recognize 132 bytes.
* **Large deletion.** Deleting 126 bytes at offset 3 reduces 64 uses
  to one. Both cuts together visit 14 nodes and make ten copies.
  P8 takes an early reset on revision one and scans a single leaf.
  Direct scans two empty roots. Both recognize four bytes.
* **Long comments.** Add an accent on the first of three lines.
  A 1,024-character ASCII comment in the first or second line gives
  the same count and total width. At period one the gather visits
  five nodes either way. The older repacker would recompute 1,032
  record bytes of widths, compared with eight on three short lines.
  The cached gather recomputes zero. Endpoint rendering still costs
  2,052 bytes with the comment on the cut versus four off it.
  Recognition receives 1,030 versus six.
* **Rejection.** An interior UTF-8 cut and stale retry at period one
  use four cut visits in total and trigger no resets.

## Why keep the sequence representation?

[Cached tree summaries](../../Applications/Trees/Cached.lean) and
[height repair](../../Applications/Trees/HeightBalance/Rebalance.lean)
support rotations on pivot-labelled trees with complete annotations.
[AVL repair](../../Applications/Trees/AVL/Rebalance.lean) specializes
to height. The rotations can preserve inorder without ordering keys,
but a search-tree insertion that drops equal keys would lose repeated
lines. The editor instead stores data in leaves and has a
shape-independent summary. Its paired construction gives a height-4
tree next to a singleton at the root for nine rows. This gap of three
already exceeds the tolerance-one repair hypothesis. A local method
needs an arbitrary-gap join and compatible builder. Balancing by cached
row count could avoid an extra height field and full rebuild spikes.
The present comparison leaves that method open.

## Replay

From the development shell run

```sh
lake build Examples.StyleBalanceCases
lake env lean --stdin <<'LEAN'
import Examples.StyleBalanceCases
open StyleRepair.TextEdit StyleRepair.TextEdit.Window
open StyleRepair.TextEdit.Window.Balance
#eval Balance.compare (run []) prepends
#eval Balance.compare (loadSource many 66) distant
#eval Balance.compare large headers
#eval Balance.compare (run []) [paste]
#eval Balance.compare large [eraseBody]
#eval Balance.trial (.every 1) (run []) [paste]
#eval Balance.trial (.every 1) longFirst [accent]
#eval Balance.trial (.every 1) longMiddle [accent]
#eval Balance.trial (.every 1) (big [useX,useX,useX]) [accent]
#eval Balance.trial (.every 1) (run [accent]) [middle, replace]
LEAN
```
