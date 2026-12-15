# Finding warnings when names change independently

For 512 lines cycling through 32 bound names, the first query with
no warning takes 8,448 scope comparisons by scanning or 528 by
checking each distinct name. After clearing the first binding, a
warning at the very start takes 31 comparisons by scanning and 527
by searching every name's positions. Use the scan for occasional
queries near the beginning. Keep per-name positions for repeated
searches deep in a file with many occurrences of a few names.

## Which edits affect an answer?

The [original client](conditional-diagnostics.md) has one name and
can select between two trees. Here a [separate reading of the same
records](../../Examples/StyleNames.lean) treats the colon and the
following Unicode scalar on a line starting with `x:` as a name
annotation. For example, `x:α?` uses α and has comment `?`. Without
both characters the name defaults to x. On other opcodes the entire
suffix stays comment. There is no normalization. A combining mark
after e is comment, so that name differs from é. Existing programs
keep their original interpretation unless this client is selected.

The first matching entry in a list of overrides wins, including a
false color. A binding edit removes all overrides for that character
and optionally installs a new first entry. Removing x's override
reveals the file header, which only supplies x. Other absent names
are unbound. Each line is compiled with the existing `Linked.build`
using its resolved local binding. The fresh report concatenates the
ordinary entry diagnostics, starting at byte 2 after the header and
LF. Each line contributes its UTF-8 width and one LF. Uppercase S
always warns about spelling. A named line warns only when unbound.

The cursor asks for the earliest warning at or after a byte position,
including inside a character or beyond EOF. One optional event per
positive-width row rules out ties between distinct events. Multiple
diagnostics per row would need an additional ordering convention.
`equivalent` proves that two scopes with headers agree at all cursors
on all bodies exactly when presence agrees for every character. A
single named line witnesses any difference, which gives at least
2^D distinguishable environments for D independently bindable
names. That statement ranges over structured rows. LF cannot be
written as a name inside a recognized record.

A change to one override leaves all other resolutions unchanged by
`resolve_other`. Only one list of potential warnings can enter or
leave the search. Exposing the list takes the earlier of its candidate
and the previous answer. Hiding it leaves the previous answer unless
that answer came from this list. In that case the other candidates
are needed. Recoloring a bound name preserves the diagnostics.

## What to retain

[The index](../../Applications/Incremental/Postings.lean) stores
each key once during construction and an increasing list of byte
positions per key. Spelling has its own permanent key. For an
arbitrary enabled-key predicate and an exact table, [the minimum
of the first qualifying positions](../../Applications/Incremental/PostingQuery.lean)
equals the scan. It is independent of bucket order. Each list is
searched from its beginning.

A smaller summary keeps just the key and one past its last position.
If every enabled reach is at most the cursor, return no warning.
Otherwise scan. For an example of the information lost, compare
`a b a b a b` with `a b b a a b` written as six four-byte named
records starting after the header. With just b bound, cursor 10
answers 10 versus 14. Both summaries have the same key order,
reaches and even the same occurrence counts if those are added.

[Repair](../../Applications/Incremental/PostingEdit.lean) takes
the start and end of a replaced row interval and the inserted rows.
It retains earlier positions, discards the interval, classifies
the new window and shifts each later position by its distance
from the old end added to the new end. Keys with empty lists drop
out. The proof needs the old table to agree with the old rows and
the byte cuts to delimit exactly that interval.

[The client](../../Examples/StyleNameEdit.lean) uses full byte
recognition and compares rows from both ends after acceptance.
It reuses the existing editor's revision checks, UTF-8 boundary
tests and movement of the selection. Rejected patches preserve the
table. Binding edits leave the body revision and selection alone.
The history theorem compares with independently spliced bytes and
the raw marker vector. It concerns selection identity and diagnostic
answers. It makes no equivalence claim for compiled colors. In the
[cases](../../Examples/StyleNameCases.lean), inserting a five-byte
record moves the selected opcode from 8 to 13. Overwriting that
opcode loses the selection. A cut inside α is malformed.

## Costs

Let N be the row count, E the number of potential events, D the
number of distinct event keys including spelling when present,
and B the override list length. These costs assume the tables that
`build` and `repair` produce. Both remove duplicate keys. The
correctness premise `Exact` checks membership, so it also admits
repeated copies of an identical bucket. Such copies add work to
queries and updates.

The [observer](../../Examples/StyleNameWork.lean)
counts scope pairs tested, separately from tag comparisons and byte
positions. A failed scope lookup may additionally test the name
against x. Width computation, character comparisons in line equality,
allocation and key encoding are outside the comparison counts.

* A scan examines at most N lines and NB scope pairs. It stops at
  the first qualifying event. It tests visibility before checking the
  cursor. A scope edit filters B pairs and may add one entry.
* A summary examines up to D keys and DB scope pairs, then possibly
  scans. Retaining just D pairs allows dropping all positions. This
  trial derives the summary by visiting E positions and D buckets.
  The guard cost assumes that work is paid once per body version.
  The convenience function `guarded` recomputes it. If the positions
  are discarded, rebuild them temporarily on the next body change.
* Sparse search checks D buckets, at most DB scope pairs and at most
  E positions. It retains D keys and E natural positions in addition
  to the source. Each offset needs enough bits for the file length.
  The table is independent of the scope.

The trials cycle through consecutive ASCII names starting at A.
Each row takes four bytes. With all names bound both indexes return
a miss without examining any positions. Clearing A exposes its
list. The late hit below queries exactly at the final A.

| Rows / names | Build duplicate tests / row tests | All bound scope tests, scan / indexed | Late hit scan rows / scope tests | Late hit sparse scope tests / positions |
|---|---:|---:|---:|---:|
| 8 / 2 | 10 / 16 | 12 / 3 | 7 / 7 | 2 / 4 |
| 512 / 1 | 511 / 512 | 512 / 1 | 512 / 0 | 0 / 512 |
| 512 / 2 | 766 / 1,024 | 768 / 3 | 511 / 511 | 2 / 256 |
| 512 / 32 | 8,416 / 16,384 | 8,448 / 528 | 481 / 7,936 | 527 / 16 |

For the last row, the summary checks A with 31 comparisons before
falling back on the late hit. Moving to the last row of the file
instead gives a miss. The summary now checks all 32 keys with 527
scope comparisons and no fallback. Sparse search adds 16 position
tests. With just one exposed name and every row using it, a late
hit can require all 512 positions.

Building first collects E keys and checks for duplicates against
the previously seen keys newest first. It then tests every row
once per distinct key, costing O(ND + N) in total apart from width
work. After an edit let U be the inserted row count after trimming
and J the size of the union of old and inserted keys. The update
deduplicates at most D + U keys, looks up each candidate list by
linear search and classifies U rows per candidate. This costs
O((D + U)J + D + U) key work, plus two filters over E positions
and a translation per suffix occurrence. Even a header-only accepted
patch can pay for both filters. A one-line insertion at byte 2 of
the 32-name trial adds é. It does 528 duplicate checks, 560 bucket
comparisons and 33 inserted row tests. Both filters together inspect
1,024 positions and all 512 shift by five bytes. Recognition already
reads the whole source. Trimming compares the first mismatching row
and all 512 matching suffix rows, with reversals of both remainders.
This approach has no sublinear edit guarantee.

## Replay

Run in the development shell. Setup gives rows, events, keys,
duplicate tests and row tests. Change gives prefix, removed, inserted
and suffix lengths in rows, then duplicate checks, bucket comparisons,
row tests, filter visits and translations. Each query reports the
answer, scan rows and scope tests, summary keys and scope tests with
the fallback scan pair, then sparse keys, scope tests and positions.
The comparison checks all three paths against fresh compilation.

```sh
lake build Examples.StyleNameCases
lake env lean --stdin <<'LEAN'
import Examples.StyleNameCases
open StyleRepair.TextEdit.Names
#eval trial 8 2
#eval trial 512 2
#eval trial 512 32
#eval trial 512 1
LEAN
```
