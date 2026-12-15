# Rewiring one compiled word gate

Replace the first `xx` in a long chain by `xy`, initially with equal
inputs. The root and every cached measure still agree. A later edit
of y must now wake the entire chain. The old reverse edges can miss
that change. The [compiled examples](../../Examples/WordRewireCases.lean)
also go in the opposite direction. Swapping the two ports can preserve
all consumers and measures yet change the first letter immediately.

## What must be checked?

[Install](../../Examples/WordRewire.lean) takes an independently
supplied plan and root. It keeps the old payloads. Use the ordinary
[input change](sparse-words.md) afterward when both the program and
its inputs change. Any failed check returns no replacement, leaving
the old version available. The unrestricted fresh build remains
available for arbitrary new bindings.

* Use `same` to change only the root. Check every instruction, including
  unreachable rows. Keep the store and policy. In the compiled control
  that discards the only join, the same letter takes zero visits
  instead of one.
* Use `fromRank i` to reuse the first i measures. Check both lengths
  cover that prefix and compare the prefix in order. Recompute every
  target equation starting at i, comparing before writing, and build
  a fresh dynamic directory. A shorter target can leave unused old
  measures beyond the new graph size. They are inaccessible, and any
  extension processes those ranks before relying on them.
* Use `single i` for equal-size plans with i in range. Compare every
  other instruction in order. The indicated gate may also be unchanged.
  This is sufficient even if downstream gates depend on it. Their
  own equations initially hold on the old store. Start propagation
  with just i pending. At most N − i gates can be processed.

The [checks](../../Applications/Parallel/PrefixCheck.lean) compare
rank and both ordered ports. Checking only the set of input edges
would accept an unreported swap in a second row. A typed network
allows only earlier gates. At a raw boundary use `checked` or
`decode` before conversion. The original `pin` turns out-of-range
references into identity, so a malformed request cannot be recovered
once it has been converted that way. Installation checks its raw root.
The word client still treats every nonzero input as the second slot.

## What can be reused?

[Redirection](../../Applications/Parallel/PrefixRewire.lean) removes
all occurrences of i from each distinct old source list, then prepends
it once per new input arc. A constant contributes no arc. The list
of consumers of i itself is untouched. From an old static schedule,
build the new directory instead. Either way the single-gate path
returns a dynamic policy. Static schedules remain canonical.
A precomputed schedule would have to reconsider transitive
dependencies for three input masks. Here the replacement pays for
one directory and discovers the work for each later change as it
arrives. The root-only path can retain either policy.

The dynamic branch of [policy validity](../../Applications/Parallel/PrefixSchedule.lean)
now requires exact consumer membership. Callers that previously
unfolded this proposition to obtain equality with a freshly built
directory must instead use membership. The fresh constructor
satisfies it for ranked graphs. Removing entries can leave empty trie
nodes. Reinserting the right arcs can change list order. Neither
affects correctness, but both matter to costs. Exact membership alone
gives no bound on the multiplicities in an arbitrary input directory.

The fixed-store proof uses a monoid with decidable equality and keeps
the seed function fixed. The suffix baseline uses the same local
update law, with every remaining rank considered pending. The client
recovers agreement with independent preparation for ordered summaries,
optional letters and gate visits at arbitrary positions through
future input changes or explicit fresh replacements. The old session
retains its own guarantees. A separately memoized location must be
invalidated on plan changes.

## Two edits of a 513-gate chain

The [trial](../../Examples/WordRewireWork.lean) compiles `xx`, 511
more appends of x and a final append of y. Edit rank 0 to `xy` or
rank 512 to append x instead. Both inputs start at the singleton true.
Each successful single edit compares 512 other instructions and reads
the two instructions at the claimed rank. The prefix checks compare
zero and 512 instructions respectively. These checks allocate range
lists in the logical model. All paths take a separately compiled
target and materialize its 513 instruction rows. Changing two rows
fails the single-gate check.

| Method | Gate evaluations | Measure trie reads / writes | Directory trie reads / writes | Old arc cells filtered |
|---|---:|---:|---:|---:|
| Fresh early | 513 | 7,711 / 4,117 | 8,252 / 4,640 | 0 |
| Prefix early | 513 | 8,224 / 0 | 8,252 / 4,640 | 0 |
| Single early | 1 | 1 / 0 | 8 / 4 | 513 |
| Fresh late | 513 | 7,711 / 4,117 | 8,248 / 4,638 | 0 |
| Prefix late | 1 | 20 / 0 | 8,248 / 4,638 | 0 |
| Single late | 1 | 20 / 0 | 46 / 23 | 2 |

These logical reads include nonempty nodes visited on the insertion
descent as well as the explicit lookups. Writes count every path
node constructed. Each new measure uses two natural additions here,
with results at most 514, at most ten bits each. Both reuse paths
compare once per evaluation. Fresh preparation also measures the two
singleton payloads. The equal starting measures stop propagation
without further notifications. A different ordered result can reach
the whole suffix, as the smaller free-monoid example demonstrates.

Each registration or removal reads a source list then rewrites
that trie path. In the early case all three source accesses are
to populated keys, twice at x (one node each way) and once at y
(two nodes each way). There is no traversal of downstream users
when the recomputed gate stays equal.

The old and new compiled graphs can each occupy 513 rows in addition
to their network representations. All three tables of measures
have 513 populated nodes. With immutable sharing both reuse paths
keep the old measure root on these edits. Fresh preparation retains
another 513 nodes. Each directory ends with 514 nonempty nodes and
1,026 arcs, storing ranks of at most ten bits. Fresh construction
builds 1,026 new list cells. The early redirection filters 513 cells,
keeps 511 and adds two entries. The late one filters two and adds
two. The single path can share all untouched lists and trie branches.
Write counts bound extra trie nodes even if superseded intermediates
are retained. Payload references, frame storage, event traces and
allocator behavior are separate. Each trace contains one entry per
evaluated rank on reuse.

### Future edits and queries

In the early case the x consumer list becomes `[0,511,…,1]` instead
of `[511,…,1,0]`. Changing x to false takes 1,021 queue comparisons
to seed the sorted frontier versus 511 after fresh registration.
Each comparison counts one pending rank examined, including when
insertion tests both order and equality. The retained 0 makes
each rank after 511 pass that first element before insertion.
Including propagation gives 1,532 versus 1,022. Both process and
write all 513 measures, using 12,341 measure reads and 4,117 path
writes, 4,134 directory reads and 1,024 notification arcs. Changing
only y from the initial version instead takes 513 comparisons in
either directory. It updates every gate, compared with just the
final gate on the old plan. In the late case y has no remaining
consumer and its change reads two directory nodes and updates nothing.

The five probes are 0, 1, 512, 513 and 514. The last misses. Together
they take 1,029 gate visits and 8,293 measure node reads on both
targets and the retained version, including after either input edit.
Each visit reads one instruction. Store reads include root tests and
left widths held by gates. There are four successful singleton payload
lookups. The trial checks both components of each response against
fresh preparation. These counts concern the original descent algorithm.
They make no claim of faster lookup.

## Replay

The first line per trial reports graph size, edited rank, fresh
directory size, directory reads and writes, store reads and writes,
then redirection reads, writes and filtered cells. The second reports
directory sizes and each repair's evaluations, changed gates, measure
reads and writes. Visit pairs give gate visits and measure reads.
Slot trials report initial and total queue comparisons, directory
reads and arcs, then the same repair counters.

```sh
lake build Examples.WordRewireWork
lake env lean --stdin <<'LEAN'
import Examples.WordRewireWork
open StackMachine.Wiring.Incremental.Rewire
#eval test 1 false
#eval test 511 false
#eval test 511 true
LEAN
```
