# Follow a use when its warning disappears

Select the second `x` in a region with two identical unbound uses. The
other region already contains an identical `x` under a binding for true.
Following the selected row gives this [checked trace](../../Examples/StyleSelectionCases.lean).

| Request | Revision and reply | Address | Byte | Text | Result |
| --- | --- | --- | ---: | --- | --- |
| Open | 0 accepted | left 1 | 4 | x | unbound |
| Append é to the first comment | 1 accepted | left 1 | 6 | x | unbound |
| Move using revision 0 | 1 stale | left 1 | 6 | x | unbound |
| Move absent row 2 | 1 missing | left 1 | 6 | x | unbound |
| Retry the move on revision 1 | 2 accepted | right 0 | 8 | x | literal true |
| Clear right binding | 3 accepted | right 0 | 8 | x | unbound |
| Amend selected comment | 4 accepted | right 0 | 8 | x! | unbound |
| Move its neighbour to the front | 5 accepted | right 1 | 10 | x! | unbound |
| Bind right to false | 6 accepted | right 1 | 10 | x! | literal false |

Offsets count UTF-8 bytes from zero in the [linked file](linked-repair.md),
including headers and LF. The retry is an explicit new request. A stale
command cannot choose a target in a later revision. In this trace the
user can reaffirm the same address because the intervening comment
change preserved it.

The selection names a source occurrence in one starting snapshot.
Amendments and context changes keep it. A move carries it through
resolution in its new context. An insertion creates a different row.
Deletion ends tracking permanently. An invalid starting address also
yields no selection. The client conflates those two absent states.
A live row with an empty issue list remains selectable. The client makes
no claim that a returning warning has the same identity as an earlier one.

## Which evidence suffices?

The [selection laws](../../Applications/Incremental/Selection.lean)
compare three choices for a single linear session.

* **Keep a current address.** Select using the tree count. On acceptance,
  adjust the ordinal for a preceding deletion or front insertion. For a
  move of the selected row, switch directly to destination zero. For
  another row, compose deletion and insertion, including moves within
  one region. Rejections leave the mark alone. This adds one optional
  side and natural number per selection and a bounded number of integer
  operations per mark per request, on top of the editor's own work.
* **Keep row identities.** The reference numbers the initial rows by
  side and ordinal. Insertions use a separate tag with the pre-edit
  revision. Each accepted insertion advances that revision. The plain
  list editor decides acceptance. A parallel list per region erases,
  transfers and prepends labels. It carries one label per current row,
  supports queries for different originals and can require a full scan.
  The lists also pay for reaching a moved or deleted row and copying
  the preceding spine. No reverse index is assumed.
  `Labels.both` materializes the left and right lists on each change.
  Keeping a deferred function of the side here could make one lookup
  exponential in the edit history. Even moving left row zero to the
  left front of a one-row file reads the previous list twice, once
  to obtain the row and once to erase it. Materializing the result
  makes this a bounded amount of label work per such move and leaves
  only the current lists reachable through the new labels.
* **Keep edit evidence.** Given the initial mark, fold over the accepted
  edits in order. `Matches.replay` proves this gives the online mark.
  The example retains six of eight requests as edits. This implementation
  stores whole accepted edits including payloads, although transport
  reads just the operation and affected positions. Retrospective lookup
  takes a pass over the log. Constructing the reference log here uses
  the plain editor. A log alone also needs the initial bounds or an
  already checked selection.

Natural numbers can grow with row count, byte length and revision.
These are logical operations and storage counts. They exclude retaining
older snapshots, measuring machine words and reconstructing the document.

`Matches.history` proves that the prepared editor flattens to a fresh
preparation of the plain source after every finite request stream.
Label lengths agree with the corresponding regions. At every side and
ordinal, the label equals the chosen original exactly when the online
mark points there. `Tracks.scan` therefore supplies an executable
independent lookup. The theorem concerns a selection from the starting
snapshot. To start tracking an inserted row one can start again from
the new snapshot. Like [queue occurrences](../../Applications/Sequences/OccurrenceCursor.lean),
labels distinguish equal payloads. Here a live payload can itself change
and the end boundary is never selected.

**Discarding all three loses information.** Start with two identical
uppercase stamps. Compare two empty comment amendments to deleting
the first row and reinserting it at the front. Both histories finish at
revision 2 with the same source, accepted reply, code and warnings at 2
and 4. The [positional cursor](cursor-repair.md) still answers at 2 in
both cases. Only the amendments preserve the first selection.
`no_recovery` rules out any function of final source session and full
compiler output that answers correctly for all histories, even with
this fixed initial file and selection.

## Reading the current answer

[Tree.locate](../../Applications/Incremental/Locate.lean) descends by
count and adds the skipped left width on each right turn. Its answer
is the indexed row paired with the start computed from the flat prefix.
Visits equal the ordinary ordinal path length, bounded by tree height.
The right region starts after both headers and the left width.

[answerAt_eq](../../Examples/StyleSelection.lean) compares revision,
reply, mark, byte, prepared row and ordered local issues with a label
scan and a fresh compile filtered at that byte. Each style record has
positive width because it includes LF. Earlier events fall strictly
before this start and later events strictly after. The argument would
need changing for simultaneous zero-width records. `focus_live` rules
out a live mark silently missing its row.

Eight prepends before one selected right row leave it at ordinal 8 and
byte 20. Navigation takes nine visits. Repacking takes a traversal and
rebuild, after which this lookup takes two visits. `focus_repack`
preserves the answer. Repeated prepends can make navigation linear.
The mark adds no balancing guarantee. The cost of re-resolving an
entire region on rebind also remains.

For a single active selection in an author tool, keep the address and
update it alongside accepted requests. Use identities or retained edits
when clients need to ask about past selections later. This experiment
assumes one ordered session. Branches can allocate the same revision,
and a stale reply supplies no reconciliation policy. Durable identifiers,
collaborative ordering and mapping parser replacements onto occurrence
edits remain separate integration questions for #481.

## Replay

From the repository development shell run

```sh
lake build Examples.StyleSelectionCases
lake env lean --stdin <<'LEAN'
import Examples.StyleSelectionCases
open StyleRepair StyleRepair.Linked StyleRepair.Linked.Cursor
open Incremental.Selection
#eval (List.range 9).map fun i => summary twins second (trip.take i)
#eval scan (labelled (sheet [upper] []) (repeats 4096)).2 (.original firstRow)
#eval (accepted comment twins trip).foldl transport (some second)
#eval scan (labelled twins trip).2 (.original second)
#eval edit pair keep == edit pair replaceFirst
#eval (summary pair firstRow keep, summary pair firstRow replaceFirst)
#eval ((inspectRow skew.1 (.right, 8)).visits,
       (inspectRow skew.1.repack (.right, 8)).visits)
LEAN
```

The trace ends on right 1 with a false literal and no issues. Scanning
after 4,096 moves of a single row returns left 0. Log
replay and scan agree on right 1. The replacement comparison prints
`true` for source equality, followed by a live and a lost mark.
The last pair is `(9, 2)`.
