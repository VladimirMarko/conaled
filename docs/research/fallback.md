# A successful lookup can gain a dependency

Consider a use of x. A local binding shadows the header. Delete
that binding while the header still defines x. The name still resolves.
Delete the header too and the use must now report an error.

A repair that keeps a cached leaf whenever the first deletion preserves
its diagnostic gets the second edit wrong. The [stale example](../../Examples/StyleFallback.lean)
applies the real header repair to that old tree and the updated scope.
It skips the root and returns no event. Refreshing both the event and
the dependencies on the first edit correctly reports x at byte two.

## What a leaf needs to remember

[Resolution](../../Examples/StyleNames.lean) consults the first
entry for a name, including a failed search. Only a missing x looks
at the header. Either Boolean value counts as a binding. An edit
to a local name removes all its old entries and optionally prepends
its new binding. Header replacement is independent.

For [each letter](../../Examples/StyleFallback.lean), always mark
a named use with bit one plus its Unicode scalar. Reserve bit zero
for the header. The selective version sets it just for a missing x,
and the conservative version for every x. An unconditional spelling
diagnostic needs neither read. A row without events needs none either.

If the changed bit is clear, both the current answer and its read
set are preserved. The [binding theorem](../../Examples/StyleFallback.lean)
also places every changed resolution value in the marked region.
A local edit away from the use preserves the
result of the local search, hence also whether the search reaches
the header. A skipped header edit either concerns a different name
or is masked by a successful local lookup. This proves the premise
needed for [skipping a subtree](affected-keys.md), since a bit
missing from the union is missing in each child.

Each refreshed tree therefore represents the same fixed rows under
the new interpretation. Project the first-event summary during
ordered search. After any sequence of edits either version gives
the fresh offset and event key at any origin and cursor, before
mapping keys to diagnostic messages. Rendering then gives the first
eligible diagnostic in the independent list report. The argument
applies to every retained prefix. In particular removing a local
binding can add a header dependency and restoring it can remove one.

## Costs

Use the [four-word mask prices](affected-keys.md#billing-an-edit)
with named rows and checked positions below 256. Compare three
policies. Full refresh maintains the filtered first-event tree alone.
Conservative and selective refresh add four words per leaf and
branch. Each retained update adds those words on each rewritten
leaf and join. Skipped subtrees may be shared. With every snapshot
retained, the extra logical mask storage is 32 bytes times the sum
of initial, rewritten leaf and rewritten branch counts.

For n uses and j = n−1 joins, setup costs n+5j plus visibility.
Each selected use pays a key test, every local entry compared through
the first match, and one unit on absence including any header check.
Pay for every old local entry scanned and every resulting entry
written on a local edit, or one write on a header edit. Charge four
per root question at the origin, including the initial one, for a
visit, end test, event inspection and offset or absence. No descent
is needed there. Full refresh pays 2n+5j plus visibility after each
edit, allowing a visit and write per leaf.

For either mask, setup adds 5n+4j, including the key position and
writing the four words. On each edit add one for the position and
2p+6a+8b plus visibility on the a refreshed uses, with p visited
nodes and b refreshed branches. This includes testing the old bit
at every visit and writing every new mask along the selected paths.
For selective tracking allow another unit per initial or refreshed
use to condition the header bit on local failure. Conservative tracking
can always set it for x. These logical costs exclude the measurement
walk, checks, allocator, time and common control overhead.

## Replay

```sh
direnv exec . lake build Examples.StyleFallback
printf 'import Examples.StyleFallback\n#eval StyleRepair.TextEdit.Names.Fallback.display\n' | direnv exec . lake env lean --stdin
```

The [driver](../../Examples/StyleFallback.lean) checks the two
marked trees and the fresh filtered tree against a scan after
every edit, with cursor at the origin, one byte later, halfway and
at the end. Only the origin query is priced. It also reads both
initial marked trees again.

Each row begins with n, edits, common setup, environment changes
and the cumulative full refresh work. Next come p, a, b and visibility
for selective then conservative repair. Four counts follow. These give
changes in resolved values (absence, true or false), visible row
diagnostics, selective read sets, and first answers at the origin.
These independent comparisons of consecutive inputs are outside
the measured repair. The last three numbers are
totals for full, conservative and selective respectively.

```text
[64, 2, 507, 2, 1142, 2, 0, 0, 0, 254, 128, 126, 256, 0, 0, 0, 0, 1663, 3635, 1163]
[64, 32, 507, 32, 18272, 32, 0, 0, 0, 4064, 2048, 2016, 4096, 0, 0, 0, 0, 18943, 41915, 1403]
[64, 32, 507, 32, 18272, 4064, 2048, 2016, 4096, 4064, 2048, 2016, 4096, 1984, 1984, 0, 31, 18943, 41915, 44027]
[64, 2, 570, 2, 1268, 2, 0, 0, 0, 26, 2, 12, 4, 0, 0, 0, 0, 1852, 1322, 1226]
[64, 32, 570, 32, 20288, 32, 0, 0, 0, 416, 32, 192, 64, 0, 0, 0, 0, 21022, 3962, 1466]
[64, 32, 563, 32, 20064, 32, 0, 0, 0, 2016, 256, 992, 512, 0, 0, 0, 0, 20791, 15347, 1459]
[64, 32, 570, 32, 19280, 416, 32, 192, 64, 416, 32, 192, 64, 31, 0, 32, 0, 20014, 3962, 4058]
[64, 64, 570, 64, 38560, 640, 48, 288, 96, 832, 64, 384, 128, 47, 32, 32, 0, 39454, 6778, 5610]
[64, 64, 507, 64, 36544, 6112, 3072, 3024, 6144, 8128, 4096, 4032, 8192, 3008, 2048, 2048, 32, 37375, 82747, 65595]
[64, 96, 563, 96, 58400, 3072, 384, 1488, 768, 6048, 768, 2976, 1536, 376, 256, 256, 32, 59447, 43763, 23283]
[64, 32, 507, 32, 19296, 32, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 19967, 1339, 1403]
```

All words have 64 names. Dense uses only x. Sparse ends in a single
x. Scattered starts each group of eight with x. Fill other positions
with z. Start with both x and the header present unless stated.
A header pair deletes and restores the header. A local pair does
the same for x. An interleaving deletes x, deletes the header, restores
x and restores the header.

* Rows 1–3 use dense with one and sixteen header pairs, then sixteen
  header pairs starting with no bindings. With local masking, selective
  repair probes just the root on every edit. Without it, full refresh
  wins by avoiding every mask test and write. Row 3 makes 2,048
  selective rechecks. Its first edit removes an absent header, leaving
  1,984 changed values and just 31 changed first answers.
* Rows 4–6 use sparse with one and sixteen header pairs and scattered
  with sixteen. The saved work depends on where the x paths meet.
* Rows 7–10 use sixteen repetitions of a local pair on sparse, an
  interleaving on sparse, an interleaving on dense and an interleaving
  followed by a header pair on scattered. In row 7, x alternates
  between a local binding and the header. Its read set changes
  32 times and its Boolean value changes 31 times. The local
  binding starts true and is restored as false. Neither value is
  absent so no diagnostic changes. In row 8, changing the
  dependencies saves sixteen leaf refreshes. In row 9, refreshing
  even three quarters of the dense uses is costly enough to favor
  full refresh.
* Row 11 starts empty on dense and adds and removes z sixteen times.
  Both masks skip equally well. Conservative wins by the 64 initial
  conditional tests.
