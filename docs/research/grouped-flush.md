# Grouping retry directory writes

For the [compiler that restarts on each offer](restart-lookup.md),
32 lost replies with a flush every eight publications now cost
173 durable trie nodes, down from 276 under eager staging. The
grouped method also constructs 270 temporary path nodes. Choose
it when durable traffic matters and temporary space is cheap.
For repeated retries near the end of an unfinished batch, indexing
immediately still saves record fetches.

## Which record survives?

[The journal directory](../../Applications/Durability/JournalTail.lean)
keeps an indexed prefix and a newest-first tail. To flush, build
a temporary trie from the tail with ordinary overwriting insertion.
Visiting the newest entry first leaves the oldest at each address.
When combining the trees, prefer every existing record in the
prefix. The compiler skips duplicates before publication, but the
directory laws also cover a batch with conflicting entries inside
it or in the prefix.

[Overlay](../../Applications/Search/PositiveTrie/Overlay.lean) describes
the tree that implements this two-stage lookup. A missing old subtree
inherits the old default. For a nonempty default it therefore blocks
the entire incoming subtree. An explicit vacant slot still accepts an
entry. Keeping those cases separate allows arbitrary old raw trees.
Adding an entry to the batch before merging has the same effect as
first filling the old slot if vacant, then merging the remaining
batch. Induction gives structural equality to chronological insertion
even at previously redundant nodes. Equality of lookups alone would
permit changing the lengths of probe paths.

[Staging](../../Applications/Search/PositiveTrie/Merge.lean) traverses
only paths present in the batch. At each overlapping node it counts
one old read. It reuses the old link if both child write counts are
zero and the current slot stays put. Otherwise it stages a new node.
A graft under an absent old link with empty default costs every
node in that batch subtree. Both old reads and writes are bounded
separately by the batch tree's node count. No payload equality is
required. For a batch made by insertion with empty default, every
node belongs to a path to an entry. On ordinary directories the
staged nodes are exactly the union of paths to keys missing from
the prefix. The bound also covers raw batch trees with redundant
vacant leaves where this last interpretation need not hold.

The [same dispatcher](../../Examples/StyleRestart.lean) now uses
grouped flushes. A committed offer still installs the exact directory
that the sequential fold produced. The phase change builds a new
directory from the ordered journal as before. This retains the
historical flag on existing entries and installs fresh entries with
the current interpretation. The original history and restart read
theorems apply under the same serialized, immutable allocation and
paired atomic selector assumptions.

## How much work moves into temporary storage?

The [checked cases](../../Examples/StyleFlushCases.lean) use eight
addresses of depth eight. After pairing and adding one they are
128, 144, …, 240 in the dense case and 128 through 135 in the
dispersed case. The trie follows low bits first. With an empty
prefix, eager staging writes 64 nodes for either set and reads
90 or 34 previously staged nodes respectively. Grouping builds
64 temporary nodes, reading 45 or 17 of them. The finished batch
has just 19 or 47 nodes respectively. All go to durable storage in
one graft. If the prefix already contains all keys, grouped staging
writes zero nodes but still builds the batch.

Sequential insertion can also postpone staging. Mark new links as
temporary and copy only the temporary nodes reachable from the last
root, skipping old links. On the dense example this would write
the same 19 nodes after constructing 64, with the 90 earlier reads
now temporary. This is a costing alternative. The measured sequential
baseline charges every write as in the earlier study. Grouping also
avoids repeated reads of old nodes, which delaying writes alone
does not guarantee.

Another choice is to keep the batch trie as a durable second root
and use the base first. The directory's `layered_eq` and `materialize`
prove the lookup comparison. With a singleton prefix at address 1
and keys at 8 and 12, a separate trie costs five nodes to save,
just as in the merged tree's changed paths. It saves the one old
node read at flush, but a hit at 12 now reads one plus four nodes
instead of four. Multiple batches would need oldest-first lookup
and a policy for eventual consolidation.

## Compiler workloads

The [observer](../../Examples/StyleFlushWork.lean) starts with one
record and prices only threshold flushes differently. It subtracts
the old flush counts from the sequential totals, then adds measured
reads of old nodes and writes from grouped staging. Boot and activation
costs stay in both columns. Each batch temporarily allocates one path
per entry and reads the already present nodes along that path.
The traversal then inspects the resulting batch nodes, including
any subtrees copied to durable storage. The final two columns count
temporary reads (construction plus traversal) and allocations
(total and maximum in a single batch). The maximum bounds temporary
trie storage even without reclaiming intermediates inside a flush.
Stack frames, arithmetic, observation work and pointer widths are
excluded. Building the batch consumes the existing tail order.

| Workload at period 8 | Maintenance reads eager / grouped | Durable trie writes eager / grouped | Temporary reads | Temporary allocations total / max |
|---|---:|---:|---:|---:|
| 32 offers each side of activation | 937 / 352 | 822 / 617 | 205 + 335 | 540 / 80 |
| 32 fresh offers with lost replies | 354 / 74 | 276 / 173 | 103 + 167 | 270 / 80 |
| First row plus 32 retries of last key | 937 / 352 | 822 / 617 | 205 + 335 | 540 / 80 |
| 31 lost replies then 128 retries of last key | 246 / 49 | 196 / 122 | 74 + 116 | 190 / 73 |
| Mixed handoff | 4 / 4 | 36 / 36 | 0 | 0 / 0 |

Scans, probe counts, tail work and record fetches match the
[previous period 8 results](restart-lookup.md#logical-traffic).
For the first row the new total of maintenance and temporary reads
is 892. Its 352 maintenance reads include 177 from unchanged builds
and 175 from flushes. A trie read on a temporary path is distinct
from fetching a journal record.

### Deferring all flushes

For a persistent linear overlay, set the period to one more than
the number of commands, starting with an empty tail. Activation
still builds from the ordered history, so a phase change can discard
unmerged directory work. The table compares this policy with
grouped staging at period 8. Fetches exclude ordered scans as above.
The last column prices a separate grouped drain of the final deferred
tail. This adds one tail cell read and one journal record fetch per
remaining entry, besides the trie costs shown.

| Workload | Extra fetches 8 / deferred | Deferred trie / tail writes | Deferred tail remaining | Drain old reads / writes / temporary allocations |
|---|---:|---:|---:|---:|
| 32 each side | 280 / 992 | 282 / 64 | 32 | 37 / 104 / 270 |
| 32 lost | 140 / 496 | 6 / 32 | 32 | 6 / 99 / 270 |
| 32 each side plus retries | 312 / 2,016 | 282 / 64 | 32 | 37 / 104 / 270 |
| 31 lost plus retries | 1,022 / 4,433 | 6 / 31 | 31 | 6 / 96 / 260 |
| Mixed | 6 / 6 | 36 / 3 | 1 | 2 / 6 / 6 |

On the second workload, even draining the deferred tail uses fewer
durable directory cells in total (137 versus 201). The 496 fetches
come from repeatedly testing older tail entries. On the fourth
workload the last key remains in the tail and each retry reads all
31 records. Immediate indexing costs just 128 extra fetches in that
trial.

### Interruption and retained roots

After seven publications the eighth offer stages 39 trie nodes,
reads five old nodes and allocates 56 temporary nodes. Interrupt
before commit, then retry, and the same batch has to be staged
again. Interrupt before acknowledgment instead and the retry
replays. Both initial interruptions return the same reply. The
trie write totals including the initial six nodes are 84 and 45.
The selected directory ends at 40 reachable nodes in both cases.

Only the final changed nodes, the journal records and any live
tail cells need durable storage before selecting the new roots.
Make child references valid before publishing their parent.
Unchanged subtrees remain shared. No intermediate temporary root
can be selected. In the append-only model the 32 lost replies cost
34 journal cells, 173 staged trie nodes and 28 tail cells, apart
from the checkpoint vector and fixed selector. The current directory
reaches 99 nodes. Every root still held for an older read must retain
its reachable nodes, tail cells and referenced records. Abandoned
staging and superseded nodes can only be reclaimed after excluding
reachability from every retained root and pending publication or
recovery. The model implements no reclamation or physical crash test.

## Replay

Each run prints period 8 then the deferred period. Work lists
ordered scans, key tests, probes, tail reads, maintenance reads,
durable trie and tail writes, and extra record fetches. Retained
gives directory size and journal cursor. Flush lists batch count,
sequential reads and writes, grouped old reads and writes, temporary
reads during construction, temporary allocations, batch nodes and
maximum batch allocation. Drain gives remaining entries and the
same grouped counters through batch nodes.

```sh
lake build Examples.StyleFlushCases
lake env lean --stdin <<'LEAN'
import Examples.StyleFlushCases
open StyleRepair.Publication StyleRepair.Publication.Restart
#eval Grouped.showTrial (Suffix.commands 32)
#eval Grouped.showTrial (Warm.interruptions 32)
#eval Grouped.showTrial (Warm.repeatKey 31 .beforeAck)
#eval Grouped.showTrial repeatTail
#eval Grouped.showTrial Handoff.program
#eval Grouped.showTrial (Warm.interruptions 7 ++ [Grouped.eighth .beforeCommit,Grouped.eighth .complete])
#eval Grouped.showTrial (Warm.interruptions 7 ++ [Grouped.eighth .beforeAck,Grouped.eighth .complete])
LEAN
```
