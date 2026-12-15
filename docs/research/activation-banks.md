# Recover the compiler phase and journal together

The [live prefix protocol](live-prefix.md) assumes that a compiler
switch commits its phase and complete journal together. The existing
[paired banks](../../Applications/Durability/SnapshotBanks.lean)
realize that transition in a typed storage model. A replacement may stop
after any number of primitive operations. **Only the selector changes
which image the next request sees.** The price here is a complete copy
for every new commitment, even an ordinary append.

## Images and assumptions

[The image](../../Examples/StyleImage.lean) contains a Boolean phase
header and a list of tagged records. First binding uses bare captures.
Last binding uses captures with one Boolean inversion flag each, so
the new reader can recover old resolutions. A false header requires
all bare records. A true header requires all flagged records. Empty
journals use the header to distinguish the phases. `decode_iff` says
decoding to an owner succeeds exactly on the image of that owner.

This checks the representation. A wrong flag of the right type, a
coherent older image and a flipped header on an empty journal can
all decode. The history theorem starts from a selected image related
to the full reference. The protocol maintains that relation. It does
not establish the provenance of externally supplied data.

The model assumes the following storage and ownership conditions.

* One serialized owner validates against the selected journal and
  holds it fixed through publication. Preparation may precede that
  interval. A restarted request loads the selected root again and
  discards the old staging buffer and unfinished plan.
* The selected bank survives inactive-bank overwrites. No outstanding
  reader, recovery cursor or stale plan can still access a bank when it
  is reused. Old snapshots held by other readers would require separate
  lifetime management.
* Each typed record is written and persisted in order. The header
  is persisted after the records and before publication. Persistence
  makes the stipulated contents recoverable. The selector changes
  atomically and durably. Both banks and staging have enough capacity
  for their images. The Lean lists impose no fixed limit.

These are assumptions on the storage primitives. No physical device,
byte encoding, concurrent read protocol or recovery from selector
corruption is verified here.

## From primitive cuts to the full reference

[The owner](../../Examples/StyleBank.lean) reloads the selected image
before each command. It plans a complete packet offer or activation
privately. A refusal, replay, conflict or duplicate activation leaves
storage alone. Only a publication or successful switch starts
replacement. A stop request applies to that replacement. A command
that issues no replacement returns its normal reply. Losing arbitrary
network replies is outside this schedule.

For a target of n records the schedule contains `2n + 3` operations.
The last three write the header, persist it and publish the selector.
`operations_allowed` proves that each attempted prefix respects the
bank model's permission predicates. `operations_eq` identifies the
actual disk after folding those primitives. [`cut_root`](../../Applications/Durability/SnapshotBanks.lean) derives the
exact cut from the existing pre-publication and complete-root laws.

| Outcome for a command that writes | Next selected image | Reference cut |
| --- | --- | --- |
| Stop after fewer than `2n + 3` primitives | Original | Before commit |
| Stop at or beyond `2n + 3` | Entire replacement | Before acknowledgment |
| Finish normally | Entire replacement | Complete |

A stop reports interruption on either side of the selector. Longer
prefixes saturate at the schedule length. The reference uses its own
full successful result to count records and choose the cut, independent
of the disk. It admits historical retries against full saved values.
`plan` relates each logical cut to private planning. `replace_eq` then
identifies the reply and decoded selected root. The
[handoff simulation](../../Examples/StyleHandoff.lean) relates these
to the full reference, whose activation extracts admitted values without
using the prepared inversion flags.

`Valid.history` preserves the complete reply list and the simulation
relation for any finite request sequence, with a fresh reload even
after interrupted writes. `Valid.read_eq` gives the same read at every
key, also applicable to any prefix. A missing outer option indicates
an undecodable selected root. A present outer option containing no
report indicates a valid owner and an absent key.

## What the trials distinguish

[The cases](../../Examples/StyleBankCases.lean) start with two original
commitments. A reversed preparation is stale and costs no writes.
Changing the selected header while leaving the old records in place
fails decoding altogether. These failures have different remedies.
A stale job can be prepared again. A malformed image needs a trusted
recovery source.

At operation six the replacement header and records have persisted.
The selector still names the first-binding bank, so a retry switches.
At seven a retry finds the last-binding bank and reports already active.
The longer trial then appends a third record. A stop at eight leaves it
absent and a stop at nine commits it without a reply. Retrying the switch
leaves this admission intact. The original lookup displays false and the
fresh lookup displays true. Reinstalling the previously valid activation
image would erase the fresh record and make its retry publish again.

A second trial stops activation at four. An old writer appends while
the selected journal still uses first binding. The next switch checks
the larger journal, preserves the old packet and rejects the last-rule
packet for the same commitment. Reusing a completed plan for two records
would omit this append.

## Costs and limits

`work` proves the operation count for arbitrary interruption points.
The ten requests in the first trial issue 30 primitive operations
in total, including the failed copies. The second trial issues 22.
The fresh command in each trial has a three-record target. A valid
reload traverses all selected records to decode tags. The first trial
therefore decodes 25 records across ten loads, before any explicit
reads. The reference's lookup, validation, recomputation and list
append costs are additional. An incompatible image can fail early.

The typed schedule rewrites everything while the owner is stopped.
Preparing the prefix beforehand moves some resolver checks out of that
interval. It saves no storage writes here. Stopping to check and rewrite
everything uses the same schedule and adds all of the binding checks
to the pause, while avoiding validation of a prepared prefix.
An interrupted retry may repeat the entire copy. Each record counts
as one typed cell even when its program is large. The observer builds
a list of primitives, and the executable list model of a record write
takes and appends a prefix. A linear count of typed operations thus
does not imply linear execution time or bounded byte cost.

## Replay

The first output shows the interruption reply, selected and inactive
headers, number of operations and retry reply at cuts zero through
eight. The cost pairs are selected records loaded and operations issued.

```sh
lake build Examples.StyleBankCases
lake env lean --stdin <<'LEAN'
import Examples.StyleBankCases
open StyleRepair.Publication Bank Evolution
#eval (List.range 9).map Bank.boundary
#eval result.1
#eval costs disk scenario
#eval costs disk race
#eval (read result.2 newUse.key, read result.2 fresh.key, read unsafeRetry fresh.key)
#eval ((send torn (switchAt .finish)).1, (send disk stale).1)
LEAN
```
