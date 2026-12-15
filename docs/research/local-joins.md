# Local joins for measured editing

The [periodic editor](measured-editing.md) bounds path lengths but
occasionally walks every retained leaf. Can we bound the work of **each**
edit without that walk? Yes, for tree navigation and copying. The
[local editor](../../Examples/StyleJoin.lean) keeps the same summary,
parser and query interface. Its worst-case tree overhead is logarithmic
in old and new row counts plus linear work for newly parsed rows.

Use local joins when avoiding a rebuild on an individual request matters.
The tradeoff is extra work on some paths. In the replay below, the local
editor creates more internal nodes on repeated prepends than a rebuild
every eight edits. It creates none for changes confined to the header.

## What changes at a join

[Balance](../../Applications/Incremental/Weight.lean) adds an invariant to
the existing measured tree. At every branch both children have positive
leaf counts and neither count exceeds three times the other. Empty roots
are allowed. This rules out internal nodes with empty subtrees, which the
ordinary validity relation permits. Counts come from the cached summary.
A long comment and a short record each contribute one leaf.

[Join](../../Applications/Incremental/WeightJoin.lean) returns the other
side for an empty input and constructs one node for comparable weights.
Suppose the left weighs more than three times the right. Write its
children as outer and inner. Join the inner child to the right input
and reattach the outer child. The right input weighs at most three times
the inner child, so descent never has to change orientation. If the
recursive result is now too heavy for the outer child, rotate once when
its nearer child weighs less than twice its farther child, twice otherwise.
The same code reverses child order throughout for a heavy right input.
Fuel comes from the cached count of the heavier tree. The proofs exclude the
fallback branches for balanced inputs.

Each join call reads a bounded number of roots and constructs at most
three internal nodes including their summaries. The counters charge
one call per level including termination, with an empty or direct join
also charged one. They count all new internal nodes, even temporary
ones. `repair_spec` uses the old sibling ratio, the original excess and
the new inner count to prove each new sibling ratio. `join_spec` preserves
the exact concatenated list including duplicates. `Joined.info` then
identifies the resulting ordered summary by the existing equal-rows law.

The [pivot tree repairs](../../Applications/Trees/HeightBalance/Rebalance.lean)
also preserve inorder without comparing keys. They work with a label at
each branch, height annotations and a bounded height excess on entry.
For example, the tolerance-one left repair tests a height difference
of two. A gap of three needs more work before that repair applies.
[AVL](../../Applications/Trees/AVL/Rebalance.lean) specializes to height.
Adapting those trees would require a pivot-aware byte partition, an
arbitrary-gap spine algorithm and preservation of duplicate occurrences.
Here the records remain at leaves and shape stays out of the summary.

## Why a split stays logarithmic

Let `R(n) = floor(log₂(n³))` for positive n and `R(0) = 0`. A child
weighs at most three quarters of its parent. Cubing gives enough slack
for a full binary log step, since twice the cube of three quarters is
less than one. Thus height is at most `1 + R(n)`, including the empty
case, and `R(n) ≤ 3 ceil(log₂ n)` for positive n. The rank is proof data.
Neither rank nor structural height is computed during an edit.

* Joining weights `x ≥ y` costs at most `1 + R(x) − R(y)` calls. In
  a recursive step both the inner child and the smaller input weigh at
  most three quarters of the heavy root. The maximum drops at least
  one rank, while the smaller original input remains fixed.
* During [partition](../../Applications/Incremental/WeightSplit.lean)
  follow the child covering the byte. Equality at a boundary goes
  right. Zero-width leaves cannot cover the byte. On ascent, join one
  survivor of weight `u` to an untouched sibling of weight `s`. Since
  `u` is no larger than its old subtree, `u ≤ 3s`. This costs at most
  `1 + R(u+s) − R(u)` calls. If `u > s`, the join is direct.
* The differences telescope separately on each side even when the
  path alternates. `Divides` bounds calls by descent edges plus the two
  final survivor ranks. `Divides.cost` therefore gives at most
  `1 + R(n)` descent visits, `3R(n)` join calls and `9R(n)` copies.
  `divide_view` identifies the same two row lists, covering item and
  local offset as ordinary partition. The split can reuse all unchanged
  subtrees outside the visited paths.

## Assembly and continued operation

The [builder](../../Applications/Incremental/WeightBuild.lean) takes
the length once and consumes two halves in order, passing the unused
suffix to the next call. Each new leaf computes its layout once. For
`f` rows it creates exactly `max(0,f−1)` internal nodes. The halves
differ by at most one. Ordinary adjacent pairing leaves a 4-to-1 root
on five equal rows. The [comparison builder](../../Examples/StyleJoinCases.lean)
uses the weighted join on pairs in successive rounds. It copes with
odd carries but may rebuild earlier nodes. On 5, 9, 64, 65 and 129 equal
rows the rounds create 5, 10, 63, 69 and 134 internal nodes respectively.
Both builders give the same heights on those examples. Only the halves
builder is used in the editor.

The two edge cuts expose the same bytes and row sequences as in the
[LF window](reparse.md). The parser sees the same fragment, including
the record at an exact boundary. Two final joins attach the fresh
fragment between the survivors. `step_eq` compares editor projections
after any patch. `correct` starts from recognized bytes and covers
arbitrary lists of patches, preserving exact bytes, revision, status,
selection and focused answer against the raw reference.

For old and new counts `n` and `m`,
[`charge_bound`](../../Examples/StyleJoinWork.lean) allows two split
budgets including discarded sides. The two final joins together take
at most `2(1+R(m))` calls and create at most `6(1+R(m))` internal nodes.
The selection check visits at most `1+R(m)` nodes in the balanced result.
Stale or out-of-range requests stop before splitting. Bad byte boundaries,
bad paste encoding and failed recognition can incur both split costs
but skip fragment construction, final joins and selection search.

These are logical counters. The replay computes them alongside a separate
execution of the edit. It counts a summary update per new internal node,
and charges fresh leaves separately. It excludes the initial load, later
focused reads, rendering endpoint records, decoding and recognition,
layout work within a leaf, integer bit costs and allocator behavior.
An arbitrarily long edited line can still be expensive. The prior
[work comparison](measured-editing.md) details those byte costs.

## Replay

The first three runs use 64 requests each. The other runs insert 64
records at once, delete through 64 records, do both in sequence, or
insert an accent then try an interior UTF-8 cut and a stale retry.
Internal nodes include split copies, fragment internals and final joins.
P8 also counts scheduled and early rebuilds. Bulk rebuilds every accepted
result. All figures exclude new leaves.

| Run | Local descent visits | Local split + final calls | Local internal nodes | P8 internal nodes | P8 scan visits | Bulk internal nodes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Prepend | 782 | 774 + 348 | 1,008 | 598 | 600 | 2,672 |
| Alternate distant edits | 772 | 644 + 384 | 836 | 840 | 1,016 | 4,672 |
| Header | 0 | 0 + 128 | 0 | 504 | 1,016 | 4,032 |
| Paste | 4 | 2 + 7 | 70 | 65 | 0 | 65 |
| Delete | 14 | 12 + 2 | 10 | 10 | 1 | 10 |
| Paste then delete | 18 | 14 + 9 | 80 | 72 | 1 | 72 |
| Accent and failures | 8 | 4 + 2 | 1 | 1 | 0 | 1 |

Local joining never gathers retained leaves for a rebuild. On prepends,
646 of the 1,008 internal nodes are split copies. Both cuts descend at
the same byte. Sharing a cut or constructing only the surviving side
could help. The loose editor creates just 254 internal nodes there but
ends at height 65 and visits 2,144 nodes for selection checks. The
local editor ends at height 11 and visits 370, P8 at height 8 with 504.
These dimensions give no wall-time ranking.

The builder tuples show input size, equality of the paired result to
the input rows, paired height, calls and copies, then halves height and
copies. Each editor comparison prints the local trial followed by loose,
P8 and bulk. Sum local `copies + internal + joins` or the other trials'
`copies + joins` to reproduce the internal node column.

```sh
lake build Examples.StyleJoinCases
lake env lean --stdin <<'LEAN'
import Examples.StyleJoinCases
open StyleRepair.TextEdit StyleRepair.TextEdit.Window
open StyleRepair.TextEdit.Window.Balance
#eval [0,1,5,9,64,65,129].map Local.builders
def compareRows (d : Source) (k : Nat) (ps : List Patch) :=
  (Local.trial d k ps, Balance.compare (loadSource d k) ps)
#eval compareRows pair 4 prepends
#eval compareRows many 66 distant
#eval compareRows many 128 headers
#eval compareRows pair 4 [paste]
#eval compareRows many 128 [eraseBody]
#eval compareRows pair 4 [paste, change 1 3 130 ""]
#eval compareRows pair 4 [accent,middle,replace]
LEAN
```
