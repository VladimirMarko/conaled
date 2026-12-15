# Retry lookup after every restart

When all 32 fresh offers lose their acknowledgments, [volatile
indexing](warm-owner.md) reads 528 ordered records and builds 4,030 trie
nodes. Keeping an immutable directory with the selected journal cuts
that to one ordered record at installation and 276 durable trie nodes.
It also costs 531 trie node reads. For a long session without losses,
prefer the volatile index. It avoids those durable writes.

## What the selector promises

One serialized owner chooses an immutable [checkpoint and linked
continuation](checkpoint-activation.md) together with an optional
[directory](../../Applications/Durability/JournalTail.lean). The atomic
choice includes a phase, checkpoint address, tail address and committed
count. The directory carries a copy of those four fields. Each command
or read loads the selector and, when present, compares that copy against
the journal root. A mismatch or missing directory takes the old full
recovery path. Offers on this path leave the directory absent until
explicit rebuilding. Rebuilding reads the selected ordered records
and constructs the trie from scratch. An invalid journal can fail
recovery, as in the mixed checkpoint test.

A matching stamp alone cannot prove a miss. In the [fork
control](../../Examples/StyleRestartCases.lean), two initial allocations
each have checkpoint address 1, no tail, first phase and one entry.
Transplanting the directory changes a replay into a fresh publication.
The guarantee requires a correctly paired root on one allocation
history. It assumes stable immutable contents, ordered staging and an
atomic selector. It excludes arbitrary corruption, cross-store imports,
address reuse under a live selector, torn writes of the selector and
concurrent publication. This is a typed storage model. It provides no
on-disk encoding or process-level crash test.

The [invariant](../../Examples/StyleRestart.lean) requires a valid
journal and, on a stamp hit, agreement of the directory with the first
record for **every** key in that phase. So a negative lookup rules out
any matching entry. A positive lookup supplies the exact capture,
including the historical flag in the new phase. No scan or per-key
certificate is needed to establish completeness on a restart under
these assumptions. The proof starts with a full validated load and
preserves agreement as follows.

* Build the trie in reverse journal order. In the batched variant,
  consult the trie first and reverse the newest-first short tail only
  on a miss. At the threshold the result equals folding entries into the trie in
  chronological order, skipping keys already present. The first match
  survives duplicates in either part. The residual length after adding
  is at most the period minus one, truncated at zero.
* For one offer use only the hit or an empty journal in the [packet
  handler](../../Examples/StyleDirectory.lean). This preserves the
  complete decision. Only a publication stages an appended capture.
  Activation reads the entire ordered journal and on a switch stages
  a new directory over the migrated records.
* Before commit the old pair remains selected even if allocation has
  advanced. Losing the acknowledgment selects the new pair just as
  completion does. These two interruptions can return the same reply
  yet make the next offer publish or replay respectively.

`Valid.next` compares the reply and exact journal disk with cold
dispatch. `correct` lifts this result to every command history and
final key against the full receipt reference. At any valid point
`Valid.drop` and `valid_rebuild` permit discarding or reconstructing
the directory. The cases compare both continuations for arbitrary
histories, and check a successful switch, old and new meanings,
same-length stale directories and retry conflicts.

## Logical traffic

This is the sequential staging baseline. The current
[grouped implementation](grouped-flush.md) produces the same
directory tree at each flush. The observer below retains the
original price of writing every intermediate path.

The [observer](../../Examples/StyleRestartWork.lean) starts with one
saved record. Full recovery reconstructs the ordered owner before
every command. Indexed trials include one initial load and build.
Period 1 flushes on each append. Period 8 allows seven recent records.
No volatile cache survives a command. Each row gives the full recovery
baseline and then the two indexed prices in period order.

| Workload | Full records / key tests | Indexed scans | Extra record fetches 1 / 8 | Key tests 1 / 8 | Probe reads 1 / 8 | Tail reads 1 / 8 | Maintenance reads 1 / 8 | Trie writes 1 / 8 | Tail writes 1 / 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 32 offers each side of activation | 2,113 / 3,632 | 34 | 0 / 280 | 0 / 224 | 380 / 370 | 0 / 504 | 937 / 937 | 822 / 822 | 0 / 56 |
| 32 fresh offers with lost replies | 528 / 528 | 1 | 0 / 140 | 0 / 112 | 177 / 170 | 0 / 252 | 354 / 354 | 276 / 276 | 0 / 28 |
| First row plus 32 retries of last key | 4,193 / 7,792 | 34 | 32 / 312 | 64 / 288 | 700 / 690 | 0 / 504 | 937 / 937 | 822 / 822 | 0 / 56 |
| 31 lost replies then 128 retries of last key | 4,592 / 4,592 | 1 | 128 / 1,022 | 128 / 1,129 | 1,450 / 1,059 | 0 / 1,127 | 340 / 246 | 266 / 196 | 0 / 28 |
| Mixed handoff | 35 / 29 | 10 | 5 / 6 | 7 / 10 | 35 / 26 | 0 / 4 | 14 / 4 | 54 / 36 | 0 / 3 |

Full records and indexed scans count the ordered data read during
recovery including activation. Add the extra fetches to get total
journal record reads. Each trie hit fetches one record eagerly,
even for a packet later rejected by the handler. On a miss, each
tested tail key fetches its record. A hit supplies the handler's
local copy. A flush fetches every previous tail entry again for
its key, with the incoming record already in hand. Thus the
128-retry trial reads 129 records with immediate insertion and
1,023 with period 8. A standalone result read follows the same
hit or miss policy without an append. Each reload also reads one checkpoint index and validates
each outer generation, position and phase tag. The trials assume
record references fit in a cell. A trie node stores an optional
record reference and two child links. A tail cell stores a record
reference and link. Keys are pairs of naturals. Probe reads count
nonempty nodes at the binary address of the paired key plus one.
Arithmetic on keys and addresses, payload sizes and pointer widths
are outside these cell counts. The directory adds a tag and two root
links to the selector on installation and each committing publication
or switch. Read-only retries need no durable update.

Key tests count the handler's ordered or singleton searches and
comparisons in a reversed tail. Packet checks, execution, activation
validation and payload equality are unchanged. Tail reads charge
the old cells for reversal on a miss, length on an append and folding
on a flush. Reversal allocates one temporary cell per reversed record.
Maintenance reads include every nonempty trie node visited during
construction, including the membership test and second descent for
each fresh flushed entry. Trie writes count every path node created,
even intermediates superseded in a batch. Tail writes count one cell
per unflushed append. We charge staging even when interrupted before
commit. The observer's own traversals are excluded.

With append-only allocation and no reclamation, peak durable storage
is the final journal allocation cursor plus both write columns for
the chosen policy, apart from fixed selector space. For the first
row the journal occupies 100 cells including two index blocks,
each charged as one cell plus its separate vector of addresses
(1 and 33 addresses). The two indexed peaks are 922 and 978 cells
plus the vectors. Both directories end with 166 reachable nodes.
With 32 lost replies the journal occupies 34 cells and the peaks
are 310 and 338, with 99 reachable nodes each. The 128-retry case
leaves 96 versus 80 reachable directory cells. Deferring seven
inserts saves writes there but magnifies repeated tail searches.
At whole batches, flushing each path separately saves no writes.
A short tail is useful when publication stops before the next flush
and the unindexed keys are seldom read.

## Replay

In the development shell run the following. Each list gives cold,
period 1 and period 8. Each successful entry ends with the selected
directory size and journal cursor. A failed reload or a reply
disagreeing with the full owner returns `none`.

```sh
lake build Examples.StyleRestartCases
lake env lean --stdin <<'LEAN'
import Examples.StyleRestartCases
open StyleRepair.Publication StyleRepair.Publication.Restart
#eval trial (Suffix.commands 1)
#eval trial (Suffix.commands 32)
#eval trial (Warm.interruptions 32)
#eval trial (Warm.repeatKey 31 .beforeAck)
#eval trial repeatTail
#eval trial Handoff.program
LEAN
```
