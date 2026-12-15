# Editing a compiled word chain

A change from `xx` to `xy` at the start of a 513-gate chain can skip
all 512 comparisons elsewhere and keep all 513 entries of the x
consumer list. Changing the same pair to `yy` still scans that list.
This distinction matters even when the cached result stays equal.

## Where the certificate comes from

The [source](../../Examples/WordChain.lean) selects an ordered pair
of x or y, appends x another m times, then appends one final x or y.
It expands to the ordinary binary term. Its compiler runs typed stack
code to emit a network. For any saved stack, `Source.build_eq` gives
the entire emitted network, its last gate as root and the restored
tail. The proof moves an arbitrary continuation past the compiled left
operand and uses preservation of the saved right slot. Thus for N = m + 2
the first pair is gate 0, each subsequent gate takes its immediate
predecessor on the left, and gate N − 1 selects the final slot on the
right. `Source.read_eq` covers every array position, including misses.

[Requests](../../Examples/WordLocal.lean) compare the expected source
against the actual descriptor, at most one natural number and three
Booleans. A mismatch returns none before any gate work. Input changes
preserve the source. Returning to the same source permits an old request
again, with the current inputs. No generation or replay protection is
implied. Use a session created by [initial load](../../Examples/WordCompact.lean)
and subsequent verified operations. The check cannot authenticate a
fabricated store or directory.

An accepted patch supplies only the first two choices or only the
last choice. `Source.change` proves the same size, an in-range rank
and agreement everywhere else. This entails acceptance by the
[independent checker](rewire.md). The converse would lose intent.
In the [two-gate tests](../../Examples/WordLocalCases.lean) both
`xy` and `yx` pass that checker as replacements for `xx`. A second
unreported change fails. Even a matching first gate and root can
belong to a stale version with a different last slot. Equal inputs
hide that difference until a later change of y.

For an independent plan, check the root and all other rows or supply
equivalent evidence. Changing the length, moving a binder or altering
sharing needs a separate argument for the rank correspondence. In
[named programs](language-programme/ordered/README.md) reuse can depend
on a row and its environment. Equal gate counts alone say little about
order or lookup work.

## Which work remains?

Initial load constructs the N typed gates, flattens them for the dynamic
directory and fills a measure trie. A compact session retains the
descriptor, directory, store, two inputs and their measures. After load,
`request`, `rebind` and `get` need no expanded term, network, array copy
or accumulating list of patches. Each gate fetch decodes the rank
directly, with at most two comparisons to m after distinguishing zero.
This costs work even on later queries. The array view is for proofs
and measurement.

[Directory maintenance](../../Applications/Parallel/PrefixDelta.lean)
compares up to two source keys on each side. Filter all copies of the
rank from each disappearing list, insert it once for each new source
and leave shared lists intact. Exact membership suffices for the sorted
pending queue. Multiplicity affects cost. Start with just the edited
rank pending. All other equations still hold on the old store. With
decidable monoid equality the [propagator](../../Applications/Parallel/PrefixPropagation.lean)
processes at most N − rank gates. Even a no-op checks one equation.
An ordered swap can change a letter with no measure write. The same
swap under a free monoid changes both gates of the small test.

For any history, `answers` compares the implementation to an independent
fold over sources and input lists. It gives the measure and indexed
letter of the denoted word, including misses, and exactly the lookup
result and visit count of fresh preparation. The old and new versions
can follow separate histories.

## Replay

In the development shell run

```sh
lake build Examples.WordLocalWork
lake env lean --stdin <<'LEAN'
import Examples.WordLocalWork
#eval StackMachine.Wiring.Incremental.Chain.trials
LEAN
```

The [trial](../../Examples/WordLocalWork.lean) starts each case from
`xx` ending in y, with both inputs the singleton true. It checks
lookups against fresh compilation before and after changing each input
separately to false. Counts are logical work, excluding observer
replays, allocation, natural number bit costs and elapsed time.

| Gates | Source walk | Stack instructions | Ordinary append visits | Other rows checked independently |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 10 | 22 | 81 | 1 |
| 513 | 2,054 | 5,132 | 2,641,951 | 512 |

Expanding the descriptor builds N pair calls and N + 1 arguments.
The [assembly model](../../Applications/Stack/AssemblyCost.lean)
counts term visits including variable paths, emitted instructions
and visits to left operands of append in ordinary code construction.
Both fresh and independently compiled targets here execute the stack
code, emit N gates and flatten N rows. An already supplied plan can
skip compilation. The independent path also reads the two rows at the
edit. The compact edit computes the old and new gates from the
descriptors, with zero other-row checks or target assembly.

For 513 gates each edit evaluated one gate, wrote no measures and
made zero queue comparisons. It read one measure trie node at rank 0,
or 20 at the last rank including the predecessor. Each independent
redirect adds two cells. Columns below give old cells scanned, new
cells added and directory trie nodes read and written.

| Edit | Independent scan / add | Independent read / write | Compact scan / add | Compact read / write |
| --- | --- | --- | --- | --- |
| xx to xy | 513 / 2 | 8 / 4 | 0 / 1 | 4 / 2 |
| xx to yy | 513 / 2 | 10 / 5 | 513 / 1 | 6 / 3 |
| Last y to x | 2 / 2 | 46 / 23 | 1 / 1 | 6 / 3 |
| xx unchanged | 513 / 2 | 6 / 3 | 0 / 0 | 0 / 0 |

Each directory update charges a lookup and insertion descent, then
the written path. Filtering also has to retain surviving entries.
For xy a fresh dynamic directory registers 1,026 arcs with 8,252 node
reads and 4,640 writes. Loading all 513 measures takes 7,711 node
reads and 4,117 writes. Fresh setup measures both payloads again.

### Later changes

Each rebind measures both singleton lists. For xy the x list now
contains gate 0 twice on the compact path. The independent redirect
instead moves gate 0 ahead of the descending suffix. These orders
change insertion work.

| Change after xy | Initial queue comparisons | Total comparisons | Notifications |
| --- | ---: | ---: | ---: |
| x, fresh | 511 | 1,022 | 1,024 |
| x, independent | 1,021 | 1,532 | 1,024 |
| x, compact | 512 | 1,023 | 1,025 |
| y, all three | 1 | 513 | 514 |

All six changes read 513 instructions, change 513 measures and take
12,341 measure node reads and 4,117 writes. Directory reads are 4,134
for x and 4,135 for y. With yy instead, y costs 514 comparisons fresh
and 513 compact because a new user is inserted only once. After the
last y becomes x, changing y touches no gates.

Probing positions 0, 1, m + 1, m + 2 and m + 3 (a miss) took 1,029
gate visits and 8,293 measure node reads for 513 gates, or 7 and 14
for two. The old version remained available after each edit. The
[lookup cost question](https://github.com/VladimirMarko/conaled/issues/1080)
also includes the final list access, here at most one cell.
