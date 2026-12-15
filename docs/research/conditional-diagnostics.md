# Finding the next diagnostic after rebinding

Use two additional balanced trees when the same source receives many
diagnostic queries across edits. One records warnings with the name
`x` bound, the other with it absent. The header selects the root.
Changing just that header byte needs no new diagnostic leaves. At 512
named lines, 32 queries with no warning took 32 root inspections
against 16,384 line inspections from a list scan. The indexes retain
2,046 extra tree nodes. For a caller that rarely asks, scanning can
avoid both the storage and the installation work.

## What can the caller observe?

The [cursor](cursor-repair.md) is a zero-based UTF-8 byte offset.
Return the first warning whose start is at or after the cursor, even
for positions inside an encoding or beyond the file. The header and
its LF take two bytes. In `-\nSé\nx\nx\n`, old spelling occurs at 2
and unbound names at 6 and 8. Cursor 4 returns the first unbound name,
7 returns the second and 9 returns nothing. A patch cutting at 4
is malformed. Header 0 or 1 leaves only the spelling warning.

[Two equivalences](../../Examples/StyleDiagnostic.lean) explain the
cache design.

* `equivalent` compares headers on every body and cursor. Exactly
  presence matters. The two bound colors agree on all diagnostics
  but produce different literals on a focused `x`. Keep the full binding
  for compilation, bytes and selection.
* `future_iff` compares bodies under all headers and cursors. The
  ordered report with the name absent determines every answer. With
  the name bound, filter out unbound warnings. Conversely the queries
  with the name absent determine that whole report. Query from the
  beginning, then from one byte past each returned start. Every record
  has positive width and at most one diagnostic. The argument would
  lose tied events in a general event layout.

The current report with the name bound cannot distinguish `x\nS\n`
from `s\nS\n`. Clearing the binding separates them. Even both reports
together cannot support arbitrary body edits. In the one-line bodies
`sS\n` and `ss\n` the second character is a comment. Inserting LF at
byte 3 of the file exposes a warning at 4 for the former alone.

These are information requirements for fixed observations. A single
unbound report with filtering suffices for header changes. Skipping a
long sequence of hidden warnings can cost a linear scan. Two cached
reaches per subtree would support both tests. This trial keeps two
separate indexes to reuse the existing scalar reach and balancing laws.
Their leaves hold the lines and classified events, with no cached code.
The theorem for one name gives no small bound on the number of classes
in a larger scope. With independent presence tests on many names, even
the sets of bound names can give exponentially many distinguishable
environments. A per-name index would need different search and update
laws.

## Composition with the byte editor

The original [grouped editor](grouped-edits.md) still plans and
recognizes a single LF window. A stale or rejected request leaves both
diagnostic indexes untouched. After acceptance the [auxiliary
routes](../../Examples/StyleDiagnosticPath.lean) gather their own
surviving siblings using the two original byte positions. They need no
rendered boundary text. The [cut agreement
lemma](../../Applications/Incremental/Repack.lean) uses equal width
functions and equal ordered lines. Even if rotations differ, each
covering split gives the same prefix, item, local offset and suffix.
Equal total width alone would allow permuting lines. The auxiliary
trees use grouped joins even when the source chooses direct installation.

[Projection of a step](../../Examples/StyleDiagnosticEdit.lean) is
exactly the adaptive editor step. For recognized initial bytes, any
initial selection and any patch history, `correct` transfers the raw
byte relation, encoding and focused answer. Independently of where
selection moves or disappears, the query agrees with recognizing the
resulting bytes and searching the compiler's full ordered report.
The two auxiliary trees stay balanced by construction. A miss reads
just the root. A hit tests the root and uses the existing descent,
counting that root once. Each query visits at most R(m) + 1 nodes for
m resulting rows and R(m) = floor(log₂(m³)), with R(0) = 0.

## What is paid for each cache?

The [work observer](../../Examples/StyleDiagnosticWork.lean) separates
source work from the additional trees. Besides the original byte and
selection work, each auxiliary tree pays the following costs.

* Start with n leaf classifications and max(n−1,0) internal builds.
  Retain 2m−1 nodes per nonempty tree, or one empty root. This counts
  logical nodes even if line payloads share storage.
* On success, visit at most twice the old tree height and collect at
  most one more frame than visits. Build k classified leaves for the
  recognized rows and max(k−1,0) internal nodes. This includes any old
  boundary lines inside the fragment. Width computation can traverse
  the full comment. No surviving outside line needs reclassification.
* Installation takes at most frames + 2 + 4R(m) join calls and at most
  three internal copies per call, including discarded intermediates.
  Changing the first byte can still make three calls per tree with zero
  copies. Replacing both header bytes can include the first body row.

The eager control builds a balanced tree of fully compiled entries after
every accepted change. The on-demand control scans lines from the start
of an available source list. It stores no extra summary. The harness
projects the source list for comparison. List extraction, validation of
the comparison, allocator effects, retained old snapshots and elapsed
time are outside these counts. A scan starting at a located cursor could
skip earlier lines. The repeated misses below start at the first line.

Start with 512 unbound named rows. Setup is excluded. Both extra trees
are counted together. The last column compares query visits to the
conditional tree, eager tree and source lines respectively.

| Workload | Source visits / calls / copies | Extra visits / calls / copies | Fresh source / classifications | Eager compiled rows | Query visits |
|---|---:|---:|---:|---:|---:|
| 8 header flips, no reads | 0 / 24 / 0 | 0 / 48 / 0 | 0 / 0 | 4,096 | 0 / 0 / 0 |
| Same, 8 reads at 2 after each | 0 / 24 / 0 | 0 / 48 / 0 | 0 / 0 | 4,096 | 352 / 352 / 16,416 |
| Bind once, 32 misses | 0 / 3 / 0 | 0 / 6 / 0 | 0 / 0 | 512 | 32 / 32 / 16,384 |
| First token becomes S | 10 / 9 / 9 | 20 / 36 / 32 | 1 / 2 | 512 | 29 / 30 / 515 |
| Paste 512 named rows before body | 10 / 11 / 9 | 20 / 22 / 18 | 513 / 1,026 | 1,024 | 34 / 33 / 515 |
| Malformed then stale, one read each | 10 / 0 / 0 | 0 / 0 / 0 | 0 / 0 | 0 | 20 / 20 / 2 |

The replacement and paste use cursors 2, 3 and 1,024. On the large
paste even the number of fresh classifications exceeds the eager row
count. One token classification and one compilation have different
costs. This comparison establishes no universal speed ordering.

## Replay

The [cases](../../Examples/StyleDiagnosticCases.lean) include duplicate
warnings, a lost or moved selection, the accented comment, a replacement
spanning the header and a row, and an EOF insertion. Trials return
`none` on a disagreement. Success reports the revision, auxiliary node
count and totals in table order by workload.

```sh
lake build Examples.StyleDiagnosticCases
lake env lean --stdin <<'LEAN'
import Examples.StyleDiagnosticCases
open StyleRepair.TextEdit.Window.Diagnostic
#eval samples 8
#eval samples 64
#eval samples 512
LEAN
```
