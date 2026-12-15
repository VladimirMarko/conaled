# Updating a compiled word without copying the full table

In a chain of 512 joins on the first input followed by one append of
the second input, change only the last letter. The [forward
repair](word-refresh.md) recombines one gate but scans 513 and constructs
a new array. Both sparse policies below visit one gate and construct ten
trie nodes. They keep the old word available for queries. This is useful
for repeated sparse changes or retained versions. Keep fresh indexing for
the two dense iteration programs when a seed measure changes. Every such
change in the trial reaches every gate.

## Which rows must be visited?

The [store](../../Applications/Parallel/PrefixStore.lean) separates
immutable instructions from per-binding measures. It uses the
[positive trie](../../Applications/Search/PositiveTrie/Counted.lean)
with the natural gate number shifted by one for the positive address.
All addresses from zero through the last gate are populated. A read
of gate i visits the binary digit count of i+1 nodes. A write constructs
that many path nodes and reuses the other branches. Input words, their
measures and the selected root are separate from the store.

The [reverse directory](../../Applications/Parallel/PrefixUsers.lean)
uses keys 0 and 1 for the two slots and i+2 for gate i. It lists a
consumer once per incoming arc, including both arcs from the same
child. Every consumer of a gate has a strictly higher rank. The
[frontier](../../Applications/Parallel/PrefixQueue.lean) keeps distinct
pending IDs in increasing order. Inserting a duplicate may still
traverse a prefix. An occurrence-preserving priority queue alone would
not establish this invariant.

* **Dynamic.** Start with direct consumers of changed seed measures.
  Take the least pending ID, read its two arguments in order, combine
  and compare to the previous value. Only a change writes the new
  measure and enqueues the consumers of that gate.
* **Static.** During setup, follow the same edges unconditionally
  and record the processing order for first-slot, second-slot and
  simultaneous changes. Replay the chosen schedule without a queue.
  Still compare outputs and skip equal writes. Neither policy traverses
  the graph on equal seed measures. Both replace the actual input words.

The [propagation invariant](../../Applications/Parallel/PrefixPropagation.lean)
says every gate outside the frontier already satisfies its equation.
An update can invalidate only a listed consumer. The current gate
cannot consume itself, and all remaining or inserted IDs are greater.
The minimum possible pending rank therefore increases by at least one
per removal. Starting with fuel equal to graph size suffices.
[Schedule replay](../../Applications/Parallel/PrefixSchedule.lean)
gives the same resulting store and number of visits as forced propagation.
Both policies restore all equations. By `fixed_iff` this means agreement
with fresh preparation at every gate, including unreachable gates.
No commutativity, cancellation or injective summary is needed.

[The client](../../Examples/WordSparse.lean) proves agreement of the
root measure, optional letter and visit count with the original array
route across edit histories. The [cases](../../Examples/WordSparseCases.lean)
connect changes to ordinary list execution. They also check why a policy
belongs to its graph. Both `xx` and `xy` have one gate. Starting with
empty slots, transplanting either policy for `xx` into `xy` misses the
edit filling y. The stale width rejects position zero. Explicit program
replacement rebuilds the graph, policy and store. There is no runtime
check of a foreign policy.

A shared gate can also block propagation. On `let z = xy in zz`, swap
the distinct singleton letters. The first gate still has width two
and one true letter. Dynamic propagation visits one gate, static visits
both and neither writes a measure. The first lookup changes because
the route reads the new payload. With the free monoid the ordered
result changes at both gates. The two references to z schedule the
second gate only once.

## Logical prices

The [trial](../../experiments/expressions/compressed/Sparse.lean)
checks both policies and the previous binding against fresh values at
all 13 positions from the [original probe](language-programme/compressed/README.md).
It also checks summaries and compares the forward repair. Compilation
and the ordinary list path are unchanged. Each sparse setup constructs
one instruction row and loads one measure per gate. The directory adds
two arcs per gate on these programs. A constant identity port would add
none for that port. The static method can drop its directory after setup.

| Program | Gates | Directory read / write nodes | Initial store read / write nodes | Schedule lengths x / y / both | Queue comparisons for the three schedules |
|---|---:|---:|---:|---:|---:|
| Short chain | 17 | 62 / 80 | 54 / 59 | 17 / 1 / 17 | 31 / 0 / 48 |
| Long chain | 513 | 4,125 / 4,639 | 4,107 / 4,117 | 513 / 1 / 513 | 1,023 / 0 / 1,536 |
| Binary grouping at 16 | 114 | 1,167 / 1,282 | 1,242 / 678 | 114 / 114 / 114 | 241 / 193 / 242 |
| Original grouping at 16 | 290 | 3,799 / 4,090 | 4,021 / 2,108 | 290 / 290 / 290 | 833 / 545 / 834 |

On the chains, change the right singleton from true to false. On the
iteration programs take the first changed binding in the [seven-edit
workload](word-refresh.md), changing the left singleton from false to
true. Both sparse policies process the same gates on these four edits.

| Program | Forward scanned / combined | Sparse processed / written | Store read / write nodes | Addition result bits | Dynamic directory visits / arcs / queue comparisons | Query gates / store nodes |
|---|---:|---:|---:|---:|---:|---:|
| Short chain | 17 / 1 | 1 / 1 | 10 / 5 | 10 | 6 / 1 / 0 | 34 / 173 |
| Long chain | 513 / 1 | 1 / 1 | 20 / 10 | 20 | 11 / 1 / 0 | 1,026 / 8,344 |
| Binary grouping | 114 / 114 | 114 / 114 | 1,920 / 678 | 8,082 | 689 / 227 / 241 | 608 / 3,639 |
| Original grouping | 290 / 290 | 290 / 290 | 6,129 / 2,108 | 21,178 | 2,123 / 579 / 833 | 1,498 / 11,043 |

The dynamic method reads one directory list per changed input and per
changed output. A miss counts the nonempty trie nodes inspected. It
attempts one insertion per arc and one removal per processed gate.
Comparisons count existing IDs examined, including duplicates. Each
insertion reconstructs at most the examined prefix plus a new cell.
Combining the initial lists can copy the first list as well. A wide
frontier can make the sorted list expensive. The static method pays
these discovery costs in preparation only and retains one ID per
schedule entry. In either case the instrumented pass produces a trace
entry per processed gate. Stack depth and peak allocator use are
unmeasured.

Each sparse recombination reads the gate instruction, its old measure
and the stored measures of its gate children. It compares one measure
pair after two seed comparisons per binding. The bit column sums binary
widths of the two natural addition results, counting zero as one bit.
Payload scans for seed measurement and equality on general monoids are
separate. With N gates, ranks and slot or gate addresses fit in
⌈log₂(N+2)⌉ bits for these graphs. A reverse arc or schedule entry
contains one rank. Trie paths also pay for converting each address to
binary. At 513 gates the 1,027 schedule entries need 10,270 unframed
bits at ten bits each. The dynamic directory retains 1,026 arcs
and 514 nonempty trie nodes. The two slots and all gates except the
last feed later operations, so every key from 0 through 513 occurs.
In general, the input of any gate in an N-gate graph has directory
key at most N. Every internal node on a key's path corresponds to
a smaller natural key, so the directory retains at most N + 1 nodes.
The 4,639 constructions during setup include superseded paths.
Neither budget includes tags or list links.

Retaining both long-chain bindings costs 513 populated measure nodes
plus ten path nodes for the edit under persistent sharing, alongside one
graph and policy. For the 114-gate program, retaining the initial and
seven successive versions has an upper bound of 114 + 5 × 678 measure
nodes, counting even intermediate nodes since superseded. The two
equal-measure changes write none. Dense updates lose the storage
advantage over array snapshots. Each version still needs both payloads
or references. Query counts include the root measure read even for a
miss and the left width read at each visited gate when it comes from
another gate. They exclude indexing inside a payload. The array route
avoids the extra trie depth on reads.

## Replay

Run `bash experiments/expressions/compressed/replay.sh`. After the
original and forward checks, each sparse setup prints the number of
gates, arc count, directory reads and writes and initial store reads
and writes. Each plan reports length, queue comparisons, directory
visits and arcs. Each edit prints the forward pair, then for each policy
the processed gates, writes, store reads and writes, addition bits,
directory visits, arcs and queue comparisons. The last pair counts
gate visits and store nodes for one set of queries. All costs describe
logical operations, excluding the observers themselves.
