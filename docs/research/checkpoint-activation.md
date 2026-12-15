# Append ordinary admissions and checkpoint the switch

[Replacing a compiler snapshot](activation-banks.md) copies the entire
journal for every new capture. A serialized owner can instead publish
one new record, keeping the checkpoint fixed. Changing interpretation
still writes every record. With 32 fresh requests on each side of one
switch, this cuts record writes from 2,177 to 97. Restart still has to
read the whole selected history in this experiment.

## Authority and continuation

The [storage layout](../../Applications/Durability/Storage.lean)
represents a flat checkpoint by an index of addresses. Later records
form a reverse linked chain. A root selects the checkpoint index and
the tip of the chain separately. The [reader](../../Applications/Durability/StoreRead.lean)
uses the committed record count as fuel, collects the chain in forward
order and checks the total length. `Valid.read_eq` recovers the entire
represented list. `Valid.recovery` also exhibits a finite fault-free
run of the existing [recovery cursor](../../Applications/Durability/Recovery.lean)
to that list.

A storage root alone does not certify that the chain belongs to this
checkpoint. [Wrap each compiler item](../../Examples/StyleCheckpoint.lean)
in an outer record whose key is the checkpoint index address and the
zero-based position in the entire selected journal. The compiler
request key remains inside. `unwrap_iff` checks the envelope exactly.
The [image decoder](../../Examples/StyleImage.lean) then checks each
item against the selected phase. Before activation the entries hold
captures. After activation they also carry the per-request flag needed
to distinguish historical answers. The phase is authoritative even
with zero records.

In `mixedRoot` two intact checkpoints have identical contents and
length. The same one-record suffix can be walked from either composite
root. It names checkpoint 3, so pairing it with checkpoint 1 fails
before dispatch. This detects a particular mix-up. A forged matching
envelope, an old but coherent root or competing continuations at the
same position need separate protection.

## What happens on interruption?

The [store operations](../../Applications/Durability/StoreWrite.lean)
use the existing `appendPlan` and `checkpointPlan` certificates.
Allocation begins at a frontier above all stored cells. Each plan
extends the old disk and represents the intended result under the new
root. Any partial persistence that only extends the old disk preserves
its selected records by `Represents.mono`. The executable before-commit
case persists **all** the fresh cells and advances the frontier, leaving
them unreachable if publication fails. It models the two sides of root
publication. The bank experiment separately models individual
write and persist boundaries.

The checked entry point [`send`](../../Examples/StyleAppend.lean)
reloads before every command and stops if decoding fails. Its helper
`dispatch` requires an owner related to the selected state by `Holds`.
Passing the original one-record owner to that helper after the switch
can lose the second commitment. In the same situation `send` reports
that the switch already happened.

The helper computes the complete private decision with the existing
[serialized owner](live-prefix.md). A new admission appends one node
linked to the previous tip. Activation validates the prepared prefix
against the current journal including its suffix, then writes a fresh
checkpoint including all the migrated evidence and clears the tip.
Replays, stale jobs, refusals, conflicts and already active retries
leave the store unchanged. `dispatch_space` proves the advance in the
allocation frontier for all three cuts. `Holds.next` uses the same
private decision across cuts via `Bank.plan`. From a represented owner
related to the full reference, `correct` gives all replies over an
arbitrary history and the reference answer at every final key.

The [interruption cases](../../Examples/StyleAppendCases.lean) start
with one capture. A second offer loses its acknowledgment. The
activation job prepared over one row must include the committed
suffix. The first activation stops before publication. Its retry stops
after publication but before acknowledgment.

| Selected state | Phase | Index | Tip | Live records | Occupied cells | Next address |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Start | First | 1 | Empty | 1 | 2 | 2 |
| Offer, reply lost | First | 1 | 2 | 2 | 3 | 3 |
| Switch before commit | First | 1 | 2 | 2 | 6 | 6 |
| Switch after commit | Last | 8 | Empty | 2 | 9 | 9 |
| Release earlier cells after commit | Last | 8 | Empty | 2 | 3 | 9 |
| Instead consolidate after commit | Last | 11 | Empty | 2 | 3 | 12 |

The interrupted switches report the same reply. Only the second leaves
activation already complete. The old capture still replays. The same
packet on a fresh key now fails content validation. The longer owner
trace checks that the old and new commitments display different Boolean
values despite giving the same warning.

## Reclamation and cost

At quiescence `Holds.compact` permits release below the start of a
freshly selected checkpoint. The caller must know that start address.
An ordinary append still needs the selected checkpoint and earlier
links. Releasing the old region while the first switch is stopped
breaks restart in the checked example. `Holds.consolidate` instead
reloads, checkpoints the same owner and releases after publication.
Neither release resets the allocator.

For each n below, start with one capture, accept n new keys, activate
once and accept n more keys. Every command completes. **Keep** never
reclaims. **Release** drops the old region immediately after activation.
**Four** consolidates and releases after every four linked appends
since the last checkpoint. Activation resets that interval. Write
counts exclude initialization, index cells, headers and root updates.
Scan counts are selected records read on restart, including extra
reloads for consolidation.

| n | Bank writes | Keep or Release writes | Four writes | Bank, Keep or Release scans | Four scans |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 7 | 4 | 4 | 5 | 5 |
| 4 | 49 | 13 | 27 | 41 | 55 |
| 8 | 161 | 25 | 69 | 145 | 189 |
| 16 | 577 | 49 | 201 | 545 | 697 |
| 32 | 2,177 | 97 | 657 | 2,113 | 2,673 |

For n = 32, all policies finish with 65 live records. The two banks
retain 129 records across both snapshots. Keep occupies 100 cells
including two indexes. Release peaks at 68 and ends at 66 cells.
Both allocate one new index containing 33 addresses. Four peaks at
132 cells and ends at 66, after writing 17 indexes containing 593
addresses in total. The final allocation frontier is 676 for Four
and 100 for Keep and Release. An index is a variable-size cell.
These counts do not price serialization, compiler work, linked heap
lookups, access to an address list, diagnostic instrumentation or time.

This comparison favors releasing at the required activation if old
roots can be retired then. Shortening the chain alone does little for
restart while the entire prefix is decoded on each request. A warm
owner or a separately validated lookup index would change that tradeoff.

The model assumes a serialized writer, durable immutable typed cells,
a recoverable fresh-address frontier even after abandoned writes, and
ordered persistence before a single atomic durable choice of phase,
pointers and count. Bounded physical storage would also need a bound
on live history and record sizes, temporary space for replacement and
failed attempts, safe reader retirement, and crash-safe reuse that
prevents old addresses from masquerading as fresh generations.
The experiment supplies neither a device implementation nor a durable
schema migration procedure.

## Replay

The state samples print phase, index, tip, count and frontier, followed
by linked length and occupancy. Each comparison prints n and then
Keep, Release and Four with costs, selected count, linked length,
occupancy and frontier. The final triple gives bank record writes,
scans and retained records.

```sh
lake build Examples.StyleAppendCases
lake env lean --stdin <<'LEAN'
import Examples.StyleAppendCases
open StyleRepair.Publication StyleRepair.Publication.Suffix
#eval [start,old,stopped,switched,released,consolidate switched].map fun d =>
  (boundary d,linked d,occupied d)
#eval (replay start Handoff.program).map Prod.fst
#eval (boundary mixedRoot,mixedRoot.pages.read.isSome,(reload mixedRoot).isSome)
#eval [0,1,4,8,16,32].map Suffix.compare
LEAN
```
