# Group the surviving rows before installing a large fragment

The [direct editor](direct-edits.md) moves the new fragment past one
sibling at a time. Pasting 512 rows before 512 rows gave 45 join calls
at nine siblings. Each small sibling can cause another descent into
the same large fragment. Grouping siblings on each side first takes
11 calls on that example. It also gives a logarithmic worst-case bound
on tree work apart from building the fresh fragment.

## Which grouping is safe?

Use the same descent and LF recognition as before. After success,
[separate](../../Applications/Incremental/WeightGroup.lean) the context
into two balanced trees. A left sibling joins onto the left end of the
prefix. A right sibling joins onto the right end of the suffix. At a
fork the outer path represents only the prefix and the inner path only
the suffix, by `Fits.compose`. Keep those results and charge both
computations. Finally join the prefix to the new fragment and that
result to the suffix.

The ordering law alone gives no useful relation between sibling sizes.
Define the mass of a path to be the total leaf count of its stored
siblings. At each attachment require the inner mass to be at most
three times the attaching sibling's count. The
[search proofs](../../Applications/Incremental/WeightReplace.lean)
establish this `Path.Light` condition. At most the entire chosen child
survives. Its count is bounded by three times its sibling's count by
the old tree's balance. One-sided searches may omit siblings, which
can only lower mass. At a fork the two inner masses add. These are
proofs about the existing search, with no runtime computation of mass.

Write R for the [cubed-count rank](local-joins.md) and f for the number
of stored siblings. If the two accumulators end with l and r rows,
`Fits.separate` bounds join calls by

```text
f + R(l) + R(r).
```

Indeed, each attaching join costs at most one plus the increase in its
accumulator's rank by `Joined.left` or `Joined.right`. The accumulator
is bounded by the inner mass. At a fork the other two outputs are
empty and contribute zero rank. With m rows in the final result, the
last two joins each cost at most `1 + R(m)`. Thus `Fits.grouped` gives
`f + 2 + 4R(m)` calls and at most three times as many new internal
nodes. It also proves balance and the ordered list of rows for every
balanced fragment, including an empty one.

## Two local exceptions

[Adaptive](../../Examples/StyleGroup.lean) uses direct installation
when the search reports one covering leaf and the recognized fragment
has one or two rows. The flag comes from the actual leaf visit. Two
equal rows on opposite sides of a fork do not qualify.

* With one new leaf, `singleton` gives the plain path copy with exactly
  f calls and f internal nodes, even when byte widths change.
* With two, the returning subtree is heavier by exactly one at every
  frame. If it exceeds the three-to-one ratio, opening its root removes
  at least one leaf from the heavy side before recursion. The inner
  child already meets the stopping test. `join_extra` therefore needs
  at most two calls at each frame, and `Focus.extra` gives at most 2f
  for the entire path. Rotations can change the shape.

All other cases use grouping. An old tree of n rows takes at most
`2(R(n)+1)` endpoint visits. At most one more sibling than visits can
be retained, including the header and EOF shortcuts. The adaptive
call bound is `max(2f, f+2+4R(m))`. The theorem `calls` gives the
looser size-only bound `4(R(n)+1) + 4 + 4R(m)`.

The [editor contract](../../Examples/StyleDirect.lean) asks each
installation method for balance, exact rows and bounds on the returned
counters. `Method.correct` transports the raw byte, status, selection
and focused-answer contract through arbitrary patch histories from
recognized inputs. [Accounting](../../Examples/StyleDirectWork.lean)
charges all new internal nodes, including any discarded within a join
or reopened later. Each requires one summary update. Building k fresh
leaves adds `max(k−1,0)` internal constructions. A moved selection
takes at most `R(m)+1` role visits. A rejected fragment pays for
descent and path storage but no joins or new measured nodes. Stale
and out-of-bounds requests skip descent. The logical counters exclude
loading, rendering boundary rows, decoding and parsing, physical
allocation and elapsed time.

## What changed in the replay?

Each cell gives endpoint visits, join calls and total internal
constructions including fresh fragment internals. The first three
workloads have 64 commands each. The last paste starts at byte 66
in the middle of 64 rows.

| Workload | Direct | Always group | Adaptive |
| --- | ---: | ---: | ---: |
| Prepend | 521 / 514 / 578 | 391 / 735 / 685 | 521 / 514 / 578 |
| Alternate distant edits | 448 / 384 / 384 | 386 / 706 / 578 | 448 / 384 / 384 |
| Header | 0 / 64 / 0 | 0 / 192 / 0 | 0 / 192 / 0 |
| Remove 16 bytes | 11 / 5 / 5 | 11 / 11 / 9 | 11 / 11 / 9 |
| Delete through 64 rows | 13 / 0 / 0 | 13 / 2 / 0 | 13 / 2 / 0 |
| Invalid opcode | 7 / 0 / 0 | 7 / 0 / 0 | 7 / 0 / 0 |
| Paste 64 rows | 7 / 21 / 85 | 7 / 9 / 71 | 7 / 9 / 71 |

Adaptive retained at most 11 siblings on prepends and six on distant
edits. It reproduced Direct's counts on both histories, including its
extra endpoint visits compared with always grouping. The header trial
exposes three joins returning existing trees per command. The deletion
of 16 bytes shows that a small surviving fragment after a multi-leaf
cut can still favor direct installation.

For equal-sized pastes before 8, 16, 32, 64, 128, 256 and 512 rows,
Adaptive takes 5 through 11 calls, compared with 6, 10, 15, 21, 28,
36 and 45 for Direct. At six interior offsets in the 64-row case,
Direct takes 21 each time. Adaptive takes 13, 10, 9, 9, 10 and 8.
In both sets Adaptive matches the join calls and copies of the
[shared split](range-edits.md). This comparison is on successful
pastes. The shared split already performs joins before recognition.

The [cases](../../Examples/StyleGroupCases.lean) print Direct,
Always group and Adaptive in that order. Each tuple contains revision,
status, selection, final height, visits, cumulative and peak frames,
calls, fresh leaves, fragment internals, join copies and role visits.
The gap tuples give n, offset, frames and three pairs of join calls
and copies for Direct, Adaptive and the shared split. These pairs
exclude the common fragment construction.

```sh
lake build Examples.StyleGroupCases
lake env lean --stdin <<'LEAN'
import Examples.StyleGroupCases
open StyleRepair.TextEdit StyleRepair.TextEdit.Window
open StyleRepair.TextEdit.Window.Balance StyleRepair.TextEdit.Window.Group
#eval Group.compare pair 4 prepends
#eval Group.compare many 66 distant
#eval Group.compare many 128 headers
#eval Group.compare many 66 [RangeEdit.nearby]
#eval Group.compare many 128 [eraseBody]
#eval Group.compare many 66 [Direct.rejected]
#eval Group.compare pair 4 [accent,middle,replace]
#eval Group.compare many 66 [Group.insert 66 64]
#eval [8,16,32,64,128,256,512].map fun n => gap n 2
#eval [4,18,34,66,98,128].map (gap 64)
LEAN
```
