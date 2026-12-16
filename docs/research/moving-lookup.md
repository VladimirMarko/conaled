# Which reads move with a proof?

In the [sibling example](../../experiments/expressions/lexical/transfer.forms)
lift the inner function from line 7 and put it in place of the inner
function on line 8. The text at the destination stays identical.
The two uses of u follow the binder inside the moved fragment.
The three uses of x now refer to the other sibling's parameter.
The three uses of P and one use of pair keep their answers. Their
negative lookups in the immediately enclosing frame have changed
address. A later insertion in that frame can hide the original P.
Checking only changed answers would miss it.

This study deals with **lexical observations of a specified fragment**.
The author supplies a cut and destination. Keep the original snapshot,
give each moved frame its original identity and project the open term
into the target environment. There is no identity inference from
matching bytes. The tool does not construct or accept a proof after
substitution. In particular it assumes neither capture avoidance nor
type preservation.

## A move splits a search

For each occurrence of a name, split the [old path](nested-lookup.md)
into internal frames and the source environment. Every internal
declaration keeps its identity. In the new path replace just the source
environment by the destination's frames. The old record gives a count
of missed frames and a terminal entry. Compare this count to the
internal length.

* If the search ended inside, retain the old result and its reads.
* Otherwise all internal frames missed. Keep that prefix and search
  the destination once per escaping name. Add the prefix length
  to the destination's miss count and use its terminal entry.

The [graft law](../../Examples/GraftedLookup.lean) permits simultaneous
environment changes as long as all **consulted internal** cells still
agree. This includes the stopping cell of an internal hit. A new
binding in a previously missed internal cell can invalidate the
decision. An internal cell beyond an earlier hit can change freely.
No agreement on the old and new external frames is needed.
The destination path is shared across occurrences in the fragment,
even when its own internal frames differ.

Expand the compact result at depth zero. With enough fuel to reach
one past each new path, this is the exact result and ordered read
record of fresh search. Subsequent writes use the new projection of
each relative read. The earlier step theorem then gives exact records
through every finite continuation, including writes to absent cells.
This is why it is safe to share one external search without sharing
all subsequent invalidation decisions.

## Replaying the change

The [driver](../../experiments/expressions/lexical/move.py) starts
with the two pinned parses of the earlier study. Frame identities are
original line and column pairs. Only binding entries are mutated.
A missing entry means absent. The final sentinel has no corresponding
table cell. Source and target must be disjoint, nonempty, valid
expression spans, start inclusive and end exclusive. The driver rejects
overlaps and missing references. Delimiting intact subtrees is supplied
by the caller. Any target reference has the same enclosing path once
all frames inside that expression are removed. This assumes lexical
nesting in the original trees and no references from outside to a
binder inside the target.

The new snapshot indexes only the moved fragment. Retain a map from
each new occurrence to its old location. The line offset changes by
the difference of the start lines, and on the first line only, the
column offset changes by the difference of the start columns. This
assumes verbatim insertion. Diagnostics show both paths and answers.
For a local answer they also display the new binder location. Outside
provider locations stay in original source coordinates. There is no
operation here to splice other file text or shift later declarations.

In the independently selected sibling move the spans run from columns
17 through 55 on each line. The selected x at 7:42 becomes the x at
8:42, with binder 8:11 in place of 7:11. Removing that x binding loses
all three x references. The u at 8:51 retains identity 7:23 for its
binder, now located at 8:23. In a second version mask P at 7:11 before
moving. The move exposes P at 2:25. Writing at 7:11 no longer
invalidates it. Inserting P at 8:11 rechecks all three uses. Removing
P at 2:25 is now invisible until the mask at 8:11 is removed.

In [enclosure](../../experiments/expressions/enclosure.forms) take
the quantified type on line 8, columns 12 through 72. Substitute it
for the application on line 18, columns 3 through 35. Both references
to t keep their local provider, now displayed at 18:10, but p and q
are unresolved. This is intentionally a lexical diagnostic on an
open expression, with no claim that a type fits a proof position.

## Discovery, relocation and table probes

The [comparison](../../experiments/expressions/lexical/count.py)
checks every redirected lookup against fresh search at the new path.
All operations start from the same parsed inputs, frames and original
snapshot. Compare building the fragment's new records using fresh
search per occurrence, fresh search once per distinct new path and
name, or redirecting the old records.

| Operation | Siblings | Enclosure |
| --- | ---: | ---: |
| Sites inspected for first target and all source occurrences | 106 | 222 |
| Old frames classified | 47 | 60 |
| Anchors relocated | 9 | 9 |
| New path entries | 43 | 71 |
| Local hits kept | 2 | 2 |
| Answers changed | 3 | 2 |
| Ordered dependency paths changed | 7 | 7 |
| Fresh probes | 20 | 57 |
| Grouped fresh probes | 14 | 48 |
| Redirected probes | 7 | 35 |
| Entries in expanded results including stops | 20 | 59 |

The first four rows are shared when retaining diagnostics and using
the same discovery algorithm. The scan finds the first target site
and inspects every old occurrence for source membership, filters the
first target path and each moved path, and records a new point, old
anchor and full path for each occurrence. In addition to the listed
table probes, redirect looks up nine old records and compares nine
prefix lengths. Each of the seven escapes tests the name cache and
builds its expanded result. The grouping alternative tests nine
path and name keys, with longer keys than the name cache. An ordinary
fresh search fills the same logical records without either cache.
Physical tuples may be shared. All three pay for the chosen output
maps, with one site, one anchor and one record reference per occurrence.
The numbers give separate counts, excluding parsing, validating the
original, hashing and diagnostic formatting. Even the largest saving
of 22 probes is small beside finding the spans by scanning.

On a subsequent write the prototype copies the environment and
record map, checks the previous physical read prefix of every moved
site and redoes a full search only on affected sites. No inverse
dependency index is assumed. Rechecks include writes that reproduce
the old value. Old snapshots and their anchor maps remain available.

The [write test](../../experiments/expressions/lexical/test_move.py)
takes every frame on any original reference path and every spelling in
the moved fragment. Each trial starts over and writes absence, a binder
at that frame, or the previously observed cell value. These three
choices can coincide. The test compares writing before the move,
writing afterwards and fresh lookup. Across 192 sibling trials,
60 occurrence rechecks changed 21 answers. Across 306 enclosure
trials, 171 rechecks changed 62 answers. Each answer comparison uses
the moved fragment before the write as its baseline.

```sh
direnv exec . lake build Examples.GraftedLookup
direnv exec . python3 -B experiments/expressions/lexical/test_move.py
direnv exec . python3 -B experiments/expressions/lexical/move.py
direnv exec . python3 -B experiments/expressions/lexical/count.py
```

The nine diagnostics for the sibling example include the spelling,
source and destination, original and relocated reads (the latter
after deleting x), provider before the move, immediately after the
move and after deletion (old, moved, new), final binder location and
recheck flag. Coordinates start at one. A null provider means no
answer. The two count vectors give the rows of the table in order.
