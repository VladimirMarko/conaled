# Replace rows on the return path

For a change within one row, the [shared split](range-edits.md) can
rebalance two outside trees, parse a single new row and then join
everything back together. Instead, keep the siblings until the parse
succeeds. Replacing a single leaf with one leaf now copies exactly the
old path. A large insertion shows the cost of this choice.

## What survives the descent?

[Collect the context](../../Applications/Incremental/WeightReplace.lean)
on a balanced measured tree, using ordered byte offsets in its width.
Follow both endpoints to the first fork. Above it keep every sibling.
Thereafter keep only left siblings on the prefix search and right
siblings on the suffix search. A single common leaf gives both offsets
and no fork. The two one-sided paths at a fork compose in a fixed order.
Install the suffix siblings first, then the prefix, then the common
ancestors. For just one endpoint use `gather` with the desired side.

`wing_spec` and `locate_spec` compare these searches with successful
one-sided partitions. The wrappers use the partition proofs to guarantee
success and recover the outside row lists. The running searches never
construct those partitions. They identify occurrences by descent, so
two identical rows at different positions can enclose a nonempty edit.
A zero-width leaf covers neither offset.

The [path laws](../../Applications/Incremental/WeightPath.lean) separate
the search from installation. Given a context fitting outside lists
`xs` and `ys`, and any balanced fragment `t`, `Fits.plug_spec` returns
a balanced tree with items `xs ++ t.items ++ ys`. Each frame passes the
original sibling directly to a [weighted join](local-joins.md). The
join may reopen an inner spine and rotate nodes. When both endpoints
hit one leaf, `Located.focus` supplies the original branch choices and
weight inequalities. With one replacement leaf the counts still satisfy
every inequality. `Focus.singleton` proves the result is the plain path
copy, with one call and one internal node per frame. This fixed-count
result allows a different byte width and summary at the leaf. It does
not cover replacing several leaves with the same number of leaves.

## Editor contract and charges

The [editor](../../Examples/StyleDirect.lean) checks revision and bounds
before descent. A header endpoint uses the two header bytes and EOF
uses an empty ending. When both offsets are below 2 or both equal
EOF, the entire body stays as one sibling. Replacing just the header
in the half-open interval `[0,2)` ends at byte 2. If a first body row
exists it participates in recognition, as in `bindFalse`.
For every in-bounds request, `Ready` supplies
the old LF window and both boundary suffixes. The UTF-8 checks, paste
decoder and recognizer therefore run before any measured joins.
`Ready.install_eq` identifies the new source with the original assembly.
The [shared transition and proof](../../Examples/StyleJoin.lean)
transport agreement on the parsed source through revision and selection
checks. `correct` composes this agreement over arbitrary patch histories from a
recognized source, including selection movement, role checks, status,
revision, exact encoded data and the focused answer.

[Work](../../Examples/StyleDirectWork.lean) charges the following logical
operations for old and new row counts n and m. Write R for the
[cubed-count rank](local-joins.md).

* Stale and out-of-bounds requests have zero tree work. Otherwise the
  search visits at most `2(R(n)+1)` nodes. Keep at most visits plus one
  sibling references, with at most one composition marker and two holes.
  Common descent uses a recursion stack bounded by the old height.
  Even a rejected fragment pays for the visits and frames.
* Only success builds f recognized body leaves and `max(f−1,0)` internal
  nodes. Each frame starts one join. Including recursive calls,
  `bound` gives at most `frames × (1+R(m))` calls, since the installed
  count only grows during ascent. Each call creates at most three
  internal nodes. Every internal construction updates a summary.
* Charge all those constructions even when another join immediately
  takes them apart. For example, pasting 64 rows into the two-row
  file rebuilds the first row along with the paste. Its 65 fresh leaves
  and one old leaf leave room for 65 internal nodes. The builder creates
  64 and installation creates six, so exactly five new internal nodes
  are discarded. Plain single-leaf replacement discards none of its new
  nodes. The counters give total construction work, without a general
  breakdown by lifetime.
* Testing a moved selection uses at most `1+R(m)` visits. An additional
  position lookup has the same bound by `Local.search_bound`. The
  counts exclude initial loading, further reads, rendering boundary
  rows, byte validation and recognition. The unchanged LF window can
  still include an arbitrarily long row. These are logical operations,
  without a physical allocation or timing model.

## Replay

The first three workloads each apply 64 patches. Each entry below
gives endpoint visits and **all** internal constructions. P8 also
gathers survivors periodically, with those extra visits shown separately.

| Workload | Direct | Shared | P8 | P8 gather |
| --- | ---: | ---: | ---: | ---: |
| Prepend | 521 / 578 | 391 / 685 | 430 / 598 | 600 |
| Alternate distant edits | 448 / 384 | 386 / 578 | 528 / 840 | 1,016 |
| Header | 0 / 0 | 0 / 0 | 0 / 504 | 1,016 |
| Paste 64 before two rows | 2 / 70 | 2 / 70 | 4 / 65 | 0 |
| Delete through 64 rows | 13 / 0 | 13 / 0 | 14 / 10 | 1 |
| Replace one opcode | 7 / 6 | 7 / 10 | 14 / 10 | 0 |
| Remove 16 bytes | 11 / 5 | 11 / 9 | 14 / 10 | 0 |
| Invalid opcode | 7 / 0 | 7 / 4 | 14 / 8 | 0 |
| Paste 64 before 64 rows | 7 / 85 | 7 / 70 | 14 / 75 | 0 |

Direct spends 457 frames and 514 join calls on prepends. It spends
384 of each on distant edits, keeping the original shape throughout.
The different endpoint counts reflect different trees left by earlier
patches. For a two-command witness insert a row at byte 66 in the
64-row file, then replace its opcode. Both plans first visit seven
nodes. Direct next visits eight and Shared seven.

At the other extreme, prepend n rows to n rows. For n from 8 to 512
by doubling, Direct visits three to nine siblings. Its join calls are
6, 10, 15, 21, 28, 36 and 45. Shared uses 5 through 11. Both build
the same fresh fragment. Direct repeatedly descends into the large
installed result to attach successively larger siblings. These samples
suggest a triangular cost in the path length. They establish no
asymptotic lower bound. Keep the shared split available for large
changes. A strategy that groups surviving siblings after recognition
could retain the rejection behavior while avoiding repeated descent.

The [cases](../../Examples/StyleDirectCases.lean) compute counters
separately from execution. Each comparison prints Direct's revision,
status, selection, height and work, then Shared visits, calls, internal
constructions and role visits, then P8 paths, internal constructions,
gather and role visits. For Direct add `internal` and `copies`.
`later` pairs Direct work with Shared endpoint work only. `grow` prints
n, frames and the two pairs of join calls and copies, excluding fragment
construction.

```sh
lake build Examples.StyleDirectCases
lake env lean --stdin <<'LEAN'
import Examples.StyleDirectCases
open StyleRepair.TextEdit StyleRepair.TextEdit.Window
open StyleRepair.TextEdit.Window.Balance StyleRepair.TextEdit.Window.Direct
#eval Direct.compare pair 4 prepends
#eval Direct.compare many 66 distant
#eval Direct.compare many 128 headers
#eval Direct.compare pair 4 [paste]
#eval Direct.compare many 128 [eraseBody]
#eval Direct.compare many 66 [RangeEdit.middleRow]
#eval Direct.compare many 66 [RangeEdit.nearby]
#eval Direct.compare pair 4 [accent,middle,replace]
#eval Direct.compare many 66 [rejected]
#eval Direct.compare many 66 [insertRow]
#eval later 66
#eval later 2
#eval later 130
#eval Direct.compare many 66 [paste]
#eval Direct.compare pair 4 [appendUse]
#eval Direct.compare pair 4 [bindFalse]
#eval [8,16,32,64,128,256,512].map grow
LEAN
```
