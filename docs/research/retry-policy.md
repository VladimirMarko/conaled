# When to consolidate a retry directory

Use a fixed append period to bound the tail created by new offers.
If retries may write and extra record fetches dominate, consider
consolidating on the first successful replay that tests at least two
tail records. At period eight this cut the 31-publication burst from
1,022 to 267 extra fetches. It cost 46 additional trie writes and one
selector change. If requests stop after the first retry, that work buys
nothing. A read-only reader can keep the fixed period.

## What survives a restart?

The [selected directory](restart-lookup.md) indexes the first occurrence
of each key in a prefix. On a miss it reverses the newest-first tail
and searches in chronological order. The [tagged lookup](../../Examples/StyleMaintenance.lean)
returns the same projected owner and counts records tested in that
search, zero on an index hit. It runs once for an indexed offer.
The [policy](../../Examples/StylePolicy.lean) sees this count only for
a successful replay. Fresh admissions, conflicts, refusals, activation
and cold fallback all give zero. A missed prefix alone would include
every new key.

* Fixed uses [grouped staging](grouped-flush.md) when an append reaches
  the configured period. Retries never write.
* Immediate uses the same append policy and also stages the whole
  tail if the count reaches a positive minimum. Minimum one takes any
  successful tail replay. Minimum two skips the oldest match. A hit
  in the prefix never writes under either rule.
* Second stores one bit alongside the selected image. A qualifying
  replay sets the bit. Another while armed stages a merge and clears
  the bit even if a different key triggered it. An intervening zero
  resets it. Thus **an indexed retry can write** to reset the bit.
  Count each successful bit change on its own, or with the merge when
  both change in one maintenance selection.
* Volatile tries the same threshold with no surviving bit. Starting
  from zero each time, it forgets every increment. Lean proves this
  makes the same maintenance decision as fixed for every count.

The application finishes first. Under the existing serialized selector
and immutable allocation assumptions, the reader may then stage a
directory and atomically select it with the returned journal and bit.
Its independent failure cut is after staging and before that selection.
The model charges the attempt even when only the prior directory
survives. The journal operation and its reply stand. A failed bit
reset can leave an old observation armed even across an activation.
The bit is only a policy hint. The threshold counts observations whose
updates survived, so a failed reset can cause an earlier merge.
A reader can explicitly start a new history with the bit cleared.
No catalog can be recovered from the bit alone.

## What is proved?

The [maintenance step](../../Examples/StyleMaintenance.lean) flushes
only a selected directory in its own phase, retaining the whole first
record including historical flags. Missing and mismatched directories
stay unavailable. The [history proofs](../../Examples/StylePolicy.lean)
start at any valid retained root, for either value of the bit. The
reply and journal disk of each step agree with reloading from the disk.
The entire disk after any history agrees with cold replay. Given a
represented reference, every reply and every subsequent result read
agree with it. This includes separate continuations at an old root.
No permission to publish a superseded root follows.

The [controls](../../Examples/StylePolicyCases.lean) cover a lost reply,
failed and successful selection, failed counter reset, restart without
a usable index and activation on both sides of commit. Old and fresh
uses yield false and true respectively after consolidation. Index
validity requires first-match agreement. That suffices for answers,
but admits extra hidden duplicate entries and gives no bound on the
initial tail. Physical reference validity and space bounds for arbitrary
imported images would require more. Costs here start at the ordinary
one-entry boot image.

## A reader with advance knowledge

Take a common retained root. Repeat the same successful tail request,
with no intervening commands, failures, mandatory final drain or other
change of state. Compare only extra record fetches after restart.
Both readers pay r fetches for the first request, at chronological
rank r starting at one. They can then defer, or consolidate the whole
tail at a reply boundary for t more fetches, its length. A consolidated
lookup costs one. No record is carried from the lookup into the flush.

For q further requests, deferral costs qr. Buying after d further
requests costs q + d(r − 1) + t. The [price proof](../../Applications/Durability/RetryChoice.lean)
shows that the minimum is attained by deferral or immediate purchase.
Consolidation strictly improves fetches when q(r − 1) > t. Adding fixed
write prices to t changes the threshold. It still omits probes, tail
reversal and memory use.

A deterministic reader that preserves its entire state after skipping
the first retry will skip every identical retry. The `repeated` theorem
applies when dispatch returns that same root. Consider any positive k,
rank r at least 2k and tail length t at least kr. If the stream ends
at the first reply, immediate consolidation costs more than k times
the minimum including the first search. If it continues for t + r more
retries, never buying costs more than k times the minimum. The theorem
`loss` proves both inequalities in the price model. This excludes a
uniform factor for these two choices over unbounded such roots. The
argument does not charge creation of the common root or cover a
globally bounded tail, surviving counters or randomized decisions.

The [concrete check](../../Examples/StylePolicyWork.lean) takes r = 10,
t = 31 and k = 3. On one retry the two paths fetch 41 and 10 records.
On 42 retries they fetch 82 and 420. Only the buyer writes 96 trie
nodes. The model uses the measured rank and tail length. The program
cross-checks the observed suffix counts at these two horizons. It
does not prove all traffic counters exact for every workload.

## Replay and charges

In the development shell run

```sh
lake build Examples.StylePolicyWork
lake env lean --stdin <<'LEAN'
import Examples.StylePolicyWork
#eval StyleRepair.Publication.Restart.Maintenance.matrix
#eval StyleRepair.Publication.Restart.Maintenance.checkLoss
LEAN
```

Start with 31 new offers with lost acknowledgments, then retry the
newest key 128 times. Restart on every request. Each row has one
ordered record scan at boot and ends at journal cursor 33. No terminal
drain is charged. The append period is chosen before seeing the stream.

| Period and rule | Extra record fetches | Trie probes | Tail reads | Trie + tail writes | Extra selector changes | Peak reverse / batch |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 fixed | 128 | 1,450 | 0 | 266 + 0 | 0 | 0 / 10 |
| 8 fixed | 1,022 | 1,059 | 1,127 | 122 + 28 | 0 | 7 / 73 |
| 8 immediate 2 | 267 | 1,440 | 245 | 168 + 28 | 1 | 7 / 73 |
| 8 second | 273 | 1,437 | 252 | 168 + 28 | 2 | 7 / 73 |
| 64 fixed or volatile | 4,433 | 461 | 4,898 | 6 + 31 | 0 | 31 / 0 |
| 64 immediate 2 | 654 | 1,350 | 992 | 102 + 31 | 1 | 31 / 260 |
| 64 second | 684 | 1,343 | 1,023 | 102 + 31 | 2 | 31 / 260 |

For period 64 the first 31 offers already cost 465 direct fetches.
Immediate adds 31 for the first retry, 31 to stage, then 127 indexed
fetches. A failed first merge followed by success raises 654 to 715,
and 96 staged retry nodes to 192. Only one merge is selected. If the
run ends after a single retry, fixed costs 496 fetches and immediate
527. Second costs 496 and one bit update. With 32 fresh offers and
no retries the four tested policies at period 64 all write six trie
nodes and 32 tail cells. The earlier comparison added a final drain.

At the other end of the recent list the oldest key is found first.
For 128 retries, minimum two leaves the tail alone at 593 fetches
and 4,898 tail reads. Minimum one costs 624 fetches but only 992 tail
reads. Inserting a prefix hit between tail retries makes second spend
three bit changes and one merge selection in the reset trial. The
phase trial scans five ordered records including two activation reloads.
Minimum one stages two batches, selects one and performs five extra
fetches. Fixed performs three.

The output gives period and rule, then four groups.

1. Ordered records scanned, direct fetches, lookup trie nodes visited,
   tail cells read, maintenance trie reads, durable trie and tail cells
   written. The observer reloads to check each answer. Its own probes
   and reloads are excluded. It replaces sequential append costs with
   grouped costs and adds retry staging separately. A merge fetches
   every recent record again. Unselected stages still count.
2. Bit-only selector changes, successful merge selections, attempted
   merges and durable trie writes for those attempts. The first two
   are additional atomic selector writes beyond ordinary publication.
   The hint occupies one bit in the second policy's selector.
3. Maximum reversed list length, maximum temporary path nodes allocated
   during a single batch and largest ordered reload in records. The
   larger of the first two bounds these two directory buffers if the
   reversed list is released before staging and paths are kept until
   staging ends. Count their sum as an upper bound if they overlap.
   This excludes the local incoming record, stack, payload bytes,
   ordered reload workspace and observer data.
4. Final reachable directory nodes plus tail cells, and journal cursor.
   Other retained roots and abandoned attempts can occupy more space.

These are logical charges under the [restart storage model](restart-lookup.md).
They exclude physical allocator behavior, reclamation and elapsed time.
