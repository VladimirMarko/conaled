# Which packet can replay a historical compiler request?

A sender offers `false` for a use of `x`. The scope binds it to false
and then true. The original resolver chose the first binding. The
current one chooses the last. The sender's old packet can be **required
for a retry** and **refused for a fresh key** on exactly the same source.

[The first-commit policy](changed-resolution.md) already distinguishes
an old commitment from a fresh request at one local owner. Here a
remote compiler can submit arbitrary typed [packets](checked-batches.md),
including stale scopes, reordered rows and corrupted values. A reader
can still ask directly for the historical report without a packet.
A sender requesting publication must pass validation every time.

## Authority and refusal order

The owner supplies the request key and the captured program. The packet
supplies an ordered sequence of operations with claimed resolutions,
one scope and one theme. The sender cannot select which resolver governs
validation. The [reference](../../Examples/StyleRemote.lean) uses the
full book of captures and committed resolutions.

1. Expand the packet into ordered query keys and values. Compare the
   keys with independent discovery on the capture. A mismatch returns
   a metadata refusal even if the content is bad too.
2. Look up the key, which consists of a session and request identifier.
   If it names the **same complete capture**, require the committed
   values. For every other capture require current last-match results.
   A different capture has no historical answer of its own at this key.
   Any mismatch returns a content refusal.
3. Submit the validated request. A matching key and input replay.
   A matching key with a different capture conflicts. A missing key
   follows the current producer and the selected publication cut.

The conflict rule matters. Changing just the service bit can leave the
ordered queries unchanged. For that different input the old packet
fails content validation. A current packet passes validation and then
conflicts. Neither changes the book. The owner has to classify the
request before checking content, but it releases no conflict decision
until validation passes.

`retry_old` proves that an honest original packet replays an original
commitment. `retry_iff` proves that a current packet can do so **exactly**
when the two resolvers agree on that captured program. `fresh_offer`
admits a current offer at a missing key. The current producer preserves
the original scope order in the metadata. Reversing the transmitted
scope to get the last binding would change the discovered keys.

## One search with selective retention

The [implementation](../../Examples/StyleRemoteWork.lean) validates
metadata using the shared-scope check, without materializing repeated
query keys. It searches the history once, compares the complete capture
on a hit and carries the classification through validation. A retained
override supplies the expected values on an incompatible retry. All
other paths use one last-match search when there is a named use. The
implementation compares each offered resolution against the resulting
ordered list until the first discrepancy. It appends only a capture
and an empty override on a fresh commit.

The owner must trust the old admitted records and the conversion,
including the distinction between an absent override and a lost one.
`deliver_eq` relates a counted decision and decoded state to the full
reference. `history` lifts this to arbitrary streams of offers and cuts.
`switch` starts from the old admitted receipts, and
`sparseRead_eq_spec` proves the corresponding read result at any key.
`historical` starts from an old acknowledgment with a ready recovered
cache. It preserves the original report through all later offers,
including refusals. The [cases](../../Examples/StyleRemoteCases.lean)
instantiate it after a crash and recovery.

The owner switches while stopped, with the meaning of values, lowering
and service calls unchanged. The results cover deliveries that arrive
after the switch. They assume one request at a time. No sender
authentication, wire decoding, concurrent migration, physical storage
or rollback guarantee follows. #752 owns the broader evolution questions.

## An old request straddling the switch

Both old attempts in this table are interrupted. The client sees no
answer before the switch. Try either packet independently afterwards.

| Where the old attempt stopped | Old false packet | New true packet |
| --- | --- | --- |
| Before commit | Content refusal | Published |
| After commit, before acknowledgment | Replayed | Content refusal |

The second row is a retry of a committed request even without a received
acknowledgment. In the longer trace the same capture also arrives under
a fresh key. Historical reads of the old and fresh keys return different
literals with the same spelling warning at byte zero.

## What must survive loss of the old evaluator?

* Keeping both evaluators can regenerate expected results from captures
  if the owner also knows which interpretation governs each commitment.
  A release label alone cannot execute a missing rule.
* Keeping incompatible answers lets the new owner drop the old
  evaluator after conversion. The frozen packet example supplies an
  explicit retained value list and retries without calling either
  resolver. An old compatible entry has no override. Its migration
  check licenses reconstruction using the current rule.
* Without that evidence an owner can decline unsupported requests.
  This sacrifices some valid retries. `no_capture_checker` proves why
  this matters. Two possible one-entry books project to the same
  capture journal, yet the same packet must replay in one and fail
  validation in the other. An owner unable to tell which book survived
  cannot safely promise the full decision contract.

## Repeated scopes

Use two original requests of sixteen named stamps in scopes of length
64. The first has opposite bindings at the two ends. The second has a
single binding at the end. Both retain the request and program. Only
the first retains sixteen old resolutions. The table counts logical
work in the owner for a single delivery after conversion.

| Offer | Metadata binding pairs | History entries | Input binding pairs | Name probes | Value pairs |
| --- | ---: | ---: | ---: | ---: | ---: |
| Original retry, first key | 64 | 1 | 64 | 0 | 16 |
| Compatible retry, second key | 64 | 2 | 64 | 64 | 16 |
| Current offer, fresh key | 64 | 2 | 0 | 64 | 16 |
| Current offer, first key | 64 | 1 | 64 | 0 | 1 |

The last refusal stops at the first value, after checking the full
metadata and input. Metadata failure avoids the history search.
[Counted lookup](../../Examples/StyleRetryWork.lean) counts a visit up
to and including a hit or to exhaustion on a miss. The columns omit
operation list construction, tag and line comparisons, theme and service
checks, building expected values, the list spine copied on append,
the [one-time compatibility check](changed-resolution.md) and sender
work. A compatible historical read from captures still runs the
ordinary current resolver for each occurrence. The shared single search
here belongs to the packet check. No timing or storage-byte estimates
are implied.

## Replay

From the development shell run

```sh
lake build Examples.StyleRemoteCases Examples.StyleRetryCases
lake env lean --stdin <<'LEAN'
import Examples.StyleRemoteCases
open StyleRepair StyleRepair.Publication Remote Evolution Shared
#eval outcome.1
#eval (sparseRead outcome.2 newUse.key, sparseRead outcome.2 fresh.key)
#eval (straddle .beforeCommit oldPacket, straddle .beforeCommit (offer after))
#eval (straddle .beforeAck oldPacket, straddle .beforeAck (offer after))
#eval batch.map fun e => (e.payload.2.map List.length).getD 0
#eval Remote.work (request deep) (pack deep)
#eval Remote.work ⟨8,1,same⟩ (pack same)
#eval Remote.work ⟨8,2,deep⟩ (offer deep)
#eval Remote.work (request deep) (offer deep)
LEAN
```

The ten replies start with replay, metadata refusal and three content
refusals. A conflict and another content refusal follow, then two
interruptions and replay. The read pair, both cuts, retained lengths
`[16, 0]` and the four work records reproduce the comparisons above.
