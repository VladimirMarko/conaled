# Relative diagnostic positions after an edit

A five-byte prepend moved 512 warning positions. The [original client](name-search.md)
recognized the whole file and translated all 512 positions. With the
[grouped editor](grouped-edits.md) the recognizer read 11 bytes. Using the
same recognition window, a local absolute index translated 511 positions.
The old first row was itself in the window. With one repeated name, the gap
index visited ten nodes during the split and built two fresh leaves
across two names. A shared tree over rows visited eleven nodes during the split and
built twelve nodes including its fresh leaves.

The number of names changes the recommendation. For frequent late queries
on one hot name, use the balanced gap tree. For infrequent queries near
the start, scan the rows if they are already available. With 512 different
names even this tiny edit took 87,550 key comparisons in shared summaries,
and more than 260,000 for the gap directory. A small edit window alone
does little to reduce those comparisons.

## Which positions change?

The cursor asks for the first visible warning whose opcode starts at or
after that byte. Each row has a byte width including LF and at most one
event at its start. The key for obsolete spelling is distinct from every
name and from the absence of an event. A name may be hidden by a binding
even when the bound value is false. See [classification, binding order
and scan semantics](../../Examples/StyleNames.lean).

Changing the operand in `x:b` to `a` can hide an event two bytes before
the edit, even at fixed width. An LF inside `sS` exposes a spelling event
in what used to be comment text. The [window proof](../../Examples/StyleSurvivors.lean)
uses the editor's two boundary records, including a row at whose very
start the right endpoint falls. It shows that the retained left rows and
right rows are disjoint parts of the old sequence. The proof compares
the widths of two prefixes and uses positivity to rule out overlap.
The executable obtains both row counts and both byte widths from the
cached siblings along the prepared path. It never needs to flatten the
old tree to discover the removed rows.

The [experiment](../../Examples/StyleRelative.lean) runs one source
edit and keeps the three indexes compared here alongside the two
[balanced variants](balanced-support.md). Only successful
recognition triggers their installation. Binding changes only affect
the predicate applied on the next query. Each index uses the current
header, with body positions starting at byte 2. Rejected cuts retain
the previous indexes, revision and selection. Status records the error.

* **Absolute lists** use [the existing repair](../../Applications/Incremental/PostingEdit.lean)
  with the window boundaries. The original separate list client still
  compares rows from both ends after full recognition. We compare both.
* **Per-name gaps** store one positive-width [span](../../Applications/Incremental/GapSpans.lean)
  from each occurrence to the next or the end, plus the initial silence
  as one number. The payload is the width minus one. To retain hits
  strictly before a cut beyond the initial silence, split at the previous
  byte and shorten the covering span. To keep hits starting at the right
  cut or later, use the opposite side at the previous byte. Its remaining
  silence becomes the initial gap. Before or at the first hit these
  operations use only the leading gap. This also covers an empty body.
  [Editing](../../Applications/Incremental/GapEdit.lean) folds the inserted
  rows backwards from the suffix gap, builds their spans and extends
  at most the last prefix span per key. The balanced joins use the
  existing scalar cursor. The [directory](../../Applications/Incremental/GapTable.lean)
  enumerates old and inserted keys, drops empty buckets by count and
  picks the earliest visible hit across the remaining trees. Decoding
  to absolute lists appears only in the proofs.
* **Shared support** stores a width, row count and list of distinct
  event keys at a [branch](../../Applications/Incremental/KeySupport.lean).
  Skip a subtree ending at or before the cursor. If it starts at or
  after the cursor, skip it when no key is visible. Otherwise search
  the left child and turn right only on a miss. The [splice](../../Applications/Incremental/SupportEdit.lean)
  takes a prefix and drops through the removed rows on the old tree
  using row counts. It decorates a fresh scalar tree for the new rows
  and joins without rotations. Repeated edits can make the tree tall.

`Relative.correct` establishes agreement of the three rendered answers
with a fresh report over the raw byte history, for every recognized
initial input, environment, selection, finite action list and cursor.
The index lemmas already agree with the ordered scan before rendering
can identify two names with the same problem. The separate
[`Matches` relation](../../Examples/StyleTextEdit.lean) accounts for
the revision, status, parse and surviving selection via a marker per
byte. Joining two lines can retire a selected opcode. Splitting them
again restores the warning but leaves the selection empty. Replacing
an opcode by itself also retires its occurrence.

## Replay

From the project root in the development shell run the
[checked cases and workloads](../../Examples/StyleRelativeCases.lean).

```sh
lake build Examples.StyleRelativeCases
lake env lean --stdin <<'LEAN'
import Examples.StyleRelativeCases
open StyleRepair.TextEdit.Names.Relative
#eval short
#eval trial 512 1
#eval trial 512 32
#eval trial 512 512
#eval forks 64
LEAN
```

After each prefix of five short histories the replay compares the
editor with the original list client. It checks the environment against
the byte reference and compares the list client and five session
indexes with fresh recognition at every cursor through one byte
beyond EOF. The theorem
`Relative.correct` supplies the marker agreement with the raw history.
The histories cover LF split and join, a fixed-width
change, a longer operand, an interior UTF-8 cut, malformed paste, stale
and out-of-range requests, header fallback, binding changes, empty
body and EOF. Larger runs check selected cursors against the original
client and scan. The retained old version is queried again after edits.

## Accounting

The [observers](../../Examples/StyleRelativeWork.lean) replay decisions
to count logical work. They can themselves traverse whole trees.
The answer theorems do not certify these counters, elapsed time,
allocation, equality of pointers or latency. In particular the comparison
session pays for all five indexes. The following columns attribute
work to the separate routes.

Each input starts with 512 named rows cycling over D different scalars
starting with A. The first two files take 2,050 bytes each. The last
takes 2,499 bytes, including multibyte names. Setup of both directories
uses the [original duplicate search and classification model](../../Examples/StyleNameWork.lean).
For D equal to 1, 32 and 512 the search uses 511, 8,416 and 130,816
key comparisons and classification uses 512, 16,384 and 262,144 row
tests respectively. Building the initial gap trees uses 512 spans and
512 − D internal nodes. Decorating the balanced source visits 1,023 nodes
and makes 511, 15,856 and 130,816 key comparisons respectively. It stores
a total of 1,023, 3,552 and 5,120 key occurrences when counted separately
at every level including leaves.

### Short edits

The first six work records isolate changes on short documents. The source
column counts planning visits. Recognition counts the bytes supplied to
the recognizer. A zero means that recognition was skipped here. Gap
leaves include any replacement of the last prefix event. Shared nodes
include newly decorated leaves.

| Action | Source | Recognition | Gap leaves | Shared nodes |
|---|---:|---:|---:|---:|
| Change b to a with a hidden | 3 | 6 | 2 | 3 |
| Change b to é | 3 | 7 | 2 | 3 |
| Cut inside é | 3 | 0 | 0 | 0 |
| Retry with stale revision | 0 | 0 | 0 | 0 |
| Delete LF before S | 4 | 5 | 0 | 2 |
| Restore LF | 2 | 6 | 1 | 4 |

The first two changes replace the middle record of three. Both touch
the last prefix occurrence of a and keep its next occurrence, which
starts exactly at the right boundary. The fixed-width edit removes b
and adds a hidden a, leaving no visible event. Rebinding can expose
all three a occurrences without another text change.

### Prepending one row

After unbinding A, prepend `x:é` and LF at byte 2. In the last input
é already occurs. The original editor recognizes all 2,055 or 2,504
result bytes after checking cuts, then finds 512 equal suffix rows.
The grouped editor plans the cut in ten visits with nine sibling
frames. It decodes the five inserted bytes and recognizes the header,
the paste and the original first row. The endpoint is the first byte
of a four-byte row, read at both ends. Rendering a boundary depends
on the length of that row even when only a small piece is used.
The two-row fragment costs two leaves and one internal node in the
source. Adaptive installation uses nine join calls and nine copies.
Checking the moved selection at byte 7 takes eleven visits. The
survivor calculation reads the nine frames and the hole once.
A stale request stops before planning. A bad cut can pay for planning
and boundary rendering even if it never reaches recognition.

The local absolute control and gap trees both enumerate the old
keys and the two inserted event keys. The lists test all 512 old
positions twice and shift 511 survivors. The local gap repair uses
the following counts.

| D | Duplicate comparisons | Old bucket comparisons | Keys processed | Inserted row tests | Split visits | Fresh spans | Join calls | Internal copies |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 3 | 2 | 2 | 4 | 10 | 2 | 18 | 16 |
| 32 | 561 | 560 | 33 | 66 | 5 | 2 | 39 | 6 |
| 512 | 131,672 | 131,328 | 512 | 1,024 | 1 | 2 | 512 | 1 |

Each key gets two cut decisions, the fresh classification pass and
a new leading gap. Only the first key has a hit before the right cut.
There is no left prefix. Empty-side joins still count as calls.
Copies include the one-sided split, internal fragment construction
and installation, including intermediates. On a general edit a key
with a prefix hit also replaces its final prefix span. Gap widths
encode the suffix shift without visiting every event in that suffix.
Directory enumeration and lookup remain linear searches per key.
The original trimmed repair has one fewer inserted row, e.g. 512
classification tests for D = 512, alongside its complete recognition,
suffix comparison and 512 translations.

Shared support takes eleven split visits in all three runs. It uses
an additional temporary two-leaf scalar build for the fresh fragment,
then constructs two decorated leaves and ten shared branches including
the fragment branch. It recomputes one width per new branch. The merge
filters out every left key also present on the right and retains the
right list as the tail. With disjoint lists of lengths a and b that
takes a × b comparisons. The three runs make 11, 2,455 and 87,550
comparisons. The counts of fresh leaf events and surviving left entries
across new nodes are 4, 30 and 506 respectively. These count final
entries at construction, excluding temporary filtering lists.

### Reading a warning

The cursor is an absolute byte offset. All names except A remain
bound in a linear list. The list column counts visible positions
tested. The gap column counts scalar tree visits after the guard.
Both directories also visit D buckets and consult the environment
for each key. The shared column includes rejected nodes. Its key
tests include repeated checks of the same name in different summaries.

| D | Cursor | Answer | Scan rows | List positions | Gap visits | Shared visits | Shared key tests |
|---:|---:|---|---:|---:|---:|---:|---:|
| 1 | 2 | 2 | 1 | 1 | 10 | 10 | 10 |
| 1 | 2,046 | 2,046 | 512 | 512 | 10 | 19 | 1 |
| 1 | 2,047 | none | 512 | 512 | 0 | 19 | 0 |
| 32 | 1,922 | 1,922 | 481 | 16 | 5 | 14 | 6 |
| 32 | 2,046 | none | 512 | 16 | 0 | 19 | 1 |
| 512 | 2 | 2 | 1 | 1 | 1 | 10 | 10 |
| 512 | 2,494 | none | 512 | 1 | 0 | 19 | 1 |

The scan starts with a row list in hand. Materializing one from the
measured editor would require a separate traversal. At D = 512 the
first row takes 511 binding comparisons. The directories use 131,327
and the shared tree uses 5,110. At the late miss on that file the
shared tree needs only 511 binding comparisons. With all names bound,
a query at 2 skips every gap tree and rejects the shared root, but
still takes 131,328 binding comparisons on either route. An efficient
environment is a separate issue from an efficient position index.

For offsets the scan advances a running base on each skipped row.
Absolute lists compare saved positions. Each enabled gap bucket
computes a starting base and checks a scalar reach, then uses the
existing cursor descent with at most one left reach check and one
right rebase per branch. The shared offset counter counts branch end
tests and right rebases. At the last hot hit it records 26, with
19 visits. The gap offset counter records just the one bucket base,
with ten visits including the leaf. These counters describe different
operations and cannot be summed as equal units.

### Old roots and repeated edits

The original hot input keeps 1,023 logical tree nodes in each relative
index. Retaining its root also retains any nodes abandoned by the new
version. For one prepend the gap route constructs two leaves and 16
internal nodes, and the shared route constructs twelve nodes. Thus
an implementation sharing untouched subtrees needs at most those
additional tree nodes for the new index, even counting transient
copies. This excludes source and temporary scalar builds, directory
cells, summary lists and the underlying rows. Each updated gap
directory builds its list anew. Summing each version's logical sizes
would count common subtrees repeatedly.

Two separate histories from the same hot root each insert 64 rows
before any new read. Each ends with 576 events and 1,151 gap nodes.
The shared tree's height rises from 10 to 74 on either side. After
prepends its last query visits 147 nodes against ten gap visits.
After appends that query takes three against thirteen. The first
query after appends takes 74 against ten. The original root still
answers at byte 2,046. In a separate history with just two events
and 510 silent rows, 64 insertions into one comment leave exactly
two gap leaves. The second event moves to byte 1,090.

Use the shared representation cautiously. Its height depends on edit
history and a small number of rebuilt nodes can still entail large
summary merges. The [balanced follow-up](balanced-support.md)
compares two merge orders and rechecks these controls. Changing the
directory search still warrants an independent comparison. The
measurements give no reason to change the single-name editor or to
require either auxiliary index on clients that rarely query.
