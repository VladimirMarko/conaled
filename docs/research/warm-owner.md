# Keeping the compiler journal warm

On the [checkpoint workload](checkpoint-activation.md) a serialized owner
can read 34 durable records instead of 2,113 across 65 commands. A cached
list already achieves this. A trie also avoids long list searches and
repeated copying on append. Its extra space and restart work make it a
poor fit for short sessions with frequent interruptions.

## What an offer can observe

[JournalIndex](../../Applications/Durability/JournalIndex.lean) keeps a
chronological list or a reverse list plus a positive-key trie. It pairs
the session and request numbers, adds one and takes the binary digits.
Injectivity rules out aliases. Building right to left gives the earliest
record priority even on duplicate keys. A new key can then be inserted
directly. Overwriting a duplicate would break first-match semantics.

[StyleKeyView](../../Examples/StyleKeyView.lean) passes the matching
record alone, or an empty journal on a miss, to the existing offer
handler. This preserves both lookups in the second phase. The first
chooses the evidence for checking returned values, possibly recovering
older code for an exact request. The second distinguishes a replay,
a conflict and a fresh submission. Checking the complete request and
packet still matters. Identical programs with different keys can require
different answers.

The handler's private next history on this projection can omit almost
everything. The [disk transition](../../Examples/StyleAppend.lean) uses
only the complete reply and submitted capture to stage an offer.
`Good.dispatch` proves equality including the selected disk at each cut.
On acknowledged publication `Good.published` proves freshness and extends
the full cache. Activation instead needs the whole chronological journal.
A checked misuse of the one-key view installs just one of two records.

## Ownership and loss

[StyleWarm](../../Examples/StyleWarm.lean) starts cold. The mode selects
how to build a missing cache. A warm owner just uses its existing cache.
A complete offer preserves it on refusal, conflict or replay. Every
activation and every injected interruption drops it, even if no write
took place. The next command reloads the selected root. A standalone
read can use the cache but does not retain a cold load.

The cache is private to the sole writer. Its lookup law must hold and
its full phase and ordered entries, including historical flags, must
match the owner represented on disk. A change of phase, order, capture
or evidence invalidates that relation, even at equal length. An external
root replacement requires discarding the cache unless the same relation
is re-established. The model has no runtime test for a stale writer.
The checked transplant across a two-record switch reports a new switch
where the correct answer is already active. A cold restart with a
mismatched checkpoint and suffix returns no reply and leaves disk intact.

`Valid.cold` compares a single command to restarting every time.
`Valid.history` preserves the relation for arbitrary command lists.
Starting with a represented reference, `correct` gives the same replies
and all final key reads as the full receipt specification. Apply it to
any prefix for interleaved reads. The [cases](../../Examples/StyleWarmCases.lean)
exercise a lost append acknowledgment, stopped and committed switches,
retries, refusals, conflicts and the distinct historical and current reads.

## Logical work

[StyleWarmWork](../../Examples/StyleWarmWork.lean) observes valid
histories. Each cold command reads the selected record count. Warm modes
pay that count only when starting without a cache. Lookup counts exclude
activation's common prefix checks. For the cold path, charge the
comparisons through the first match or end, once for submission and
once more for second-phase evidence after metadata passes. The warm
path does one eager directory search per offer, even on malformed
metadata. It pays the handler's remaining comparisons on a hit only.
A trie visit counts a nonempty node including the root, bounded by
the binary address length. A trie insertion constructs that many
path nodes as there are digits, including the terminal node.

| Fresh offers before and after switch | Cold reads | Warm reads | Cold key tests | List directory tests | Trie visits | List spine cells | Indexed spine cells | Trie build + update nodes | Final rows + trie nodes |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 each | 41 | 6 | 62 | 36 | 26 | 44 | 19 | 40 + 56 | 9 + 36 |
| 16 each | 545 | 18 | 920 | 528 | 151 | 560 | 67 | 129 + 234 | 33 + 89 |
| 32 each | 2,113 | 34 | 3,632 | 2,080 | 380 | 2,144 | 131 | 282 + 540 | 65 + 166 |

The list copies the retained spine on append. The index pays for
reversals at load and activation and one cons per retained append.
The table excludes temporary handler lists, disk writes, key encoding
arithmetic and observer work. Rows count list entries, with record
references also held in the trie. These are logical counts, with no
assumption about allocator reuse, byte size or elapsed time.

* All fresh searches miss. The largest run still supplies 128 packet
  rows and compares 128 metadata binding pairs. Row volume measures
  input, not the number of values inspected. Neither cache eliminates
  program equality, code reconstruction or value checks.
* Add 32 exact retries of the first or last new-phase key. This adds
  1,088 or 2,080 list tests versus 224 or 320 trie visits, respectively.
  Both warm handlers add 64 local key comparisons and no durable reads.
  Injecting a cut before acknowledgment on every last-key replay drops
  the cache even though the replay writes nothing. Total warm reads
  rise to 2,049 and trie construction to 17,208 nodes.
* Start instead with 32 fresh offers, each committed with acknowledgment
  lost. All three paths scan 528 records. The trie builds 4,030 nodes,
  visits 177 and retains nothing. The list does 528 key tests with no
  index maintenance. Prefer cold recovery on this schedule.

## Replay

Each pair below gives the list then the indexed run. In order the fields
are cold reads and key tests, warm reads, list tests, trie visits, local
key tests, spine cells, trie build and update nodes, packet rows, metadata
binding comparisons, final retained rows and trie nodes.

```sh
lake build Examples.StyleWarmCases
lake env lean --stdin <<'LEAN'
import Examples.StyleWarmCases
open StyleRepair.Publication StyleRepair.Publication.Warm
#eval both (Suffix.commands 4)
#eval both (Suffix.commands 16)
#eval both (Suffix.commands 32)
#eval both (repeatKey 0 .complete)
#eval both (repeatKey 31 .complete)
#eval both (repeatKey 31 .beforeAck)
#eval both (interruptions 32)
#eval both Handoff.program
LEAN
```
