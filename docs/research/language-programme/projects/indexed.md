# Should we rebalance a shared word?

Keep the [existing lookup](../compressed/README.md) by default.
Add [a second directory](../../../../Applications/Parallel/PrefixChunks.lean)
for repeated deep probes at fixed lengths, or to enumerate output without
visiting shared empty regions. A smaller gate count by itself is a poor
reason to choose either route.

In the 16-step trial both programs produce 500045128044799860254 letters.
The table counts internal decisions on hits, excluding the final leaf.
Depth is the longest path through original gates from the output.
Reversing the two singleton payloads changes answers but leaves all
these counts intact.

| Program | Gates | Depth | Join calls | New links | First, old → new | Last, old → new | 13 probes, old → new |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Repeated squaring | 114 | 82 | 642 | 642 | 50 → 66 | 82 → 66 | 608 → 733 |
| Ordinary grouping | 290 | 290 | 1363 | 1395 | 290 → 50 | 18 → 66 | 1498 → 663 |

A root test rejects both out-of-range probes. The other eleven include
the first two letters, boundaries of the preceding iteration, the index
2^64, midpoint and last letter. On the first program one boundary regresses
from 3 to 66 decisions. The last letter alone repays 642 calls plus 642
links after 81 requests if each costs one decision and everything else
is free. The mixed workload never recovers that setup under this tariff.
On the second program it saves 835 decisions per batch, covering calls
and links in four batches. Include three input row or port reads and a
push per processed gate, plus the final port fetch, for a fuller tariff.
A port can be immediate. Each step in the original reader looks up the
gate and reads the left port for its width. The tree follows a pointer
and inspects the left summary. Both compare and may subtract. Physical
latencies could easily change the tradeoff.

## Contract

Each input leaf stores a slot number and its known positive width.
Identity and zero-length slots become empty trees. In gate order,
fetch two earlier descriptions, join and push a root with counters.
The join from the [editor](../../../../Applications/Incremental/WeightJoin.lean)
balances **occurrences**, so neither a long chunk nor a shared child
requires splitting. There is no deduplication of output positions.
The graph and its measured table remain available.

[Stack compatibility](../../../../Examples/WordChunks.lean) gives the
same saved tail as the ordinary compiler and a model of the decoded
word at every compiled output. The proof uses network representation,
including both subwords, without requiring dead gates to contribute
to the result. Equal-length rebinding of each input preserves the tree
on a fixed program and output. Read from the current payloads. Moving
one true letter across the boundary between two slots can preserve
the entire word and its total but make the old tree answer false.
No validity across rewiring is assumed.

With C positive-width occurrences in a word of length L, the checked
bounds are C ≤ L, at most 1 + 3 ceil(log₂ C) visits including the leaf
on a hit, and one guard test before any traversal. A list payload adds
offset + 1 cells. In the skew trial at index 8191 the new reader visits
seven nodes against 64 original gates, yet both must walk 8192 cells.
Random access would require other payload storage or a charged conversion.

Enumeration threads a suffix from right to left, retaining the output
in order. For C > 0 it visits exactly 2C − 1 nodes and appends L cells
across leaves. Empty costs one visit. Stack depth follows balanced
height, in addition to list append. This operation materializes the
answer. For comparison a perfectly split tree from the expanded slot
list takes C leaves and C − 1 links for C > 0. The small control also
pays to produce that list using tree items with recursive append and
to compute its length. The 512-gate left chain gives 512 → 9 decisions
at the first letter and 1 → 12 at the last, versus 9 and 10 for the
fully split tree. The full split already needs 2^128 leaves on 128
doublings of a singleton. Doubling an empty input the same way leaves
one empty root and no links. A naive graph walk still tries to reach
2^128 empty leaves. The baseline enumeration in the trial prunes
zero-width gates explicitly.

## Space and preprocessing

The [pool proof](../../../../Applications/Parallel/PrefixChunkCost.lean)
allows repeated descriptions and preserves earlier roots and children.
For G gates including unused ones, it witnesses a pool of P internal
descriptions, where P is the sum of charged copies and P ≤ G(3 + 9G).
Row i from zero uses at most 1 + 3i calls with at most three links per
call. A simple doubling takes one link. Doubling and then appending one
singleton at every stage takes 2372 links in 64 stages and 8921 in 128.
The large previous tree must be joined against a tiny one each time.

Retain the G old rows. Charge G build rows and all P links even if
some would be collectible, plus the immediate slots, empty descriptor
and result handle. Allow a transient join stack proportional to its
calls. These are logical charges assuming shared child references.
The existential pool is proof data. It neither implements a packed
arena nor measures Lean heap residency, structural copying of arrays,
or serialized bytes. Serializing the unfolded tree could be exponential.

For the two-slot runs a handle occupies bits(P + 2), with bits(0) = 1.
The printed arena budget uses two handles, a count, a width and a
zero reach bit per link, then G + 1 handles for roots. Use field sizes
for the largest count and width among rows and seeds. Each intermediate
link concatenates pieces of that gate's result, even inside rotations.
A gate can at most double the previous maximum, so G + 1 count bits
and G + bits(maximum input width) width bits suffice. Literal fields
use binary magnitudes. These budgets omit framing. For the 114 gates
the links take 102078 bits, roots 1150 and build counters 390. The
290 gates use 224595, 3201 and 1399. The original measured widths
and true counts take 7968 bits for 114 gates and 20879 or 20901
for 290. Allow two original port references per gate plus a root
at bits(G + 2) each, row indices if explicit, and both measured
seeds and payloads in either case. The original true counts and
diagnostic build counters use sums of individual bit lengths.
Length and count measurement traverses the original payload lists.
Both the synthetic and compiled programs bind the two seed measures
once at setup. The list-cell column counts only the subsequent
payload lookup. For instance, the large chunk requires an initial
measurement of 8192 letters even for a probe at index zero.
For arbitrary precision arithmetic charge operand lengths as well,
including the request index even on a miss. Addition, order,
subtraction and small constant multiplication can all cost linear
work in those lengths.

## Replay

Run `bash experiments/expressions/indexed/replay.sh` from the root.
[Query](../../../../experiments/expressions/indexed/Query.lean)
first imports the previous independent recurrence. It checks all
sampled lookups and compares complete enumeration against original
edges and an unfolded tree when C ≤ 4096 for these fixed payloads.
The limit on C alone gives no protection against huge individual slots.

Each row prints name, gates, original depth, output length, original
measure bits, join calls, copied links, C and enumeration visits
(zero if skipped), the three space charges and a list of queries.
For each query read old gate visits, new visits **including** the leaf,
fully split visits including the leaf (zero if skipped), and list
cells read. A miss gives zeros. Separate instrumentation such as
depth measurement and the second traversal for the offset belongs to
the comparison harness.
