# When can a new version take over?

An old journal passes an upgrade check. One more request commits,
but its acknowledgment is lost. The retry reaches the new version.
Should it publish, replay or reject the request? An answer about
the earlier journal cannot settle that question. The upgrade has
to account for the last commitment, even though the caller never
saw a reply.

This is the design assessment for [#752](https://github.com/VladimirMarko/conaled/issues/752).
It extends the [initial survey](durable-evolution-security-protocols.md)
with an observation contract, an audit of available proofs and a
bounded experiment. I inspected local definitions at
[9799d5aa](https://github.com/VladimirMarko/conaled/commit/9799d5aaba7c5b2857bfe80b5f6d20e0da21f8f8)
and the external sources linked below on 2026-12-15. The proposed
laws and examples below are paper arguments except where identified
as existing Lean results. No external system was tested.

A fixed-version durable program may keep its existing contract.
A live upgrade may transfer only volatile state. For example,
[Hayden et al., Kitsune, PDF pp. 4–5](https://www.cs.umd.edu/~mwh/papers/kitsune-journal.pdf)
describe reaching explicit update points across threads, transferring
data and recovering the corresponding control locations. When the
client also requires durability, it needs an answer for a crash
between those actions.

## Choose what the observer may ask

For each supported direction fix an old invariant, a new invariant,
a translation of requests and an independently specified answer for
each allowed observation. Include errors, identity reuse and the
ordering of externally effective actions. For a deterministic read
`q`, require that the new read on the converted state, interpreted
in the agreed answer space, equals the required answer for `q`.
For an operation, require the same correspondence for the reply
and a related successor. Induction then gives the comparison for
finite sequences. With nondeterministic failure schedules, require
every target trace to match an allowed reference trace, specifying
which internal steps may be hidden. A progress promise needs
additional evidence. A relation accepting every reply would fail
even a two-request replay versus new-publication test.

| Change | Required observation | A reason to reject |
|---|---|---|
| Representation equivalence | Decode to the same ordered records in both directions. Preserve all keyed reads and retries. | A reversed list decoded in stored order changes the first record. |
| Directed meaning change | Display each historical answer as committed. Apply the new rule only to fresh work. An old retry must compare against the original request and answer. | Recomputing an old answer under the new rule changes its retry decision. |
| Enrichment | Return the historically correct extra fact from an identified source, or expose uncertainty if the query allows it. | The source cannot distinguish two demanded answers. |
| Deliberate loss | For a reporting copy retain the number and sum of measurements per channel. Its allowed reads are exactly those aggregates and their functions. | A client still expects the time of the first measurement or per-request replay. |

The last two contracts have different directions. Given an extra
fact one can project back to the old state. Having the old state
does not in general determine the enrichment. For the summary,
histories with values [2, 5] and [5, 2] agree on the specified
answers and disagree on the first value. If the summary accepts
future readings, incrementing the count and adding the value
preserves the same contract. A durable service still promising
per-key retries would have to keep that evidence separately.

## Three independent checks

1. **Lossless conversion.** Store an oldest-first sequence as a pair
   of its length and its reversal. Decode only if the length agrees,
   then reverse. Reversal twice gives the original. On a well-formed
   pair the other composite also restores both fields. In
   [Upgrade.lean](../../Applications/Durability/Upgrade.lean),
   `newestFirst`, `decode_convert`, `read_restarts` and
   `retry_after_upgrade` check the left inverse, unchanged optional
   decoding and exact replay of an acknowledged record from a ready
   history through finite interruptions. The example with digits 4
   and 9 reads 49. A matching length alone cannot detect reordered
   entries.
2. **Narrowing.** Consider a journal with arbitrary signed integer
   readings and a target restricted to −128 through 127. Keep the
   exact integer for every retained identity. Scan the entire journal,
   accepting iff each reading is in range. For each accepted entry
   the bounded value projects back to the same integer. Map this
   proof over the list to preserve order and keys. Accept [−128, 127]
   and reject [−129] and [128], even if the offending entry is hidden
   by a later update. A future old-format request outside the range
   needs a specified rejection or a different representation. If the
   contract requires accepting every formerly legal request, the
   narrower service fails that contract on the next such request.
3. **Missing provenance.** Two instruments report the same value 7
   under the same key. In one possible history the report came from
   the lab instrument and in the other from the field instrument.
   Both old encodings are identical because the source was omitted.
   A function on those bytes must give the same label in both worlds.
   Exact recovery therefore needs an independent log binding that
   key and epoch to the instrument. If the product permits an
   `unknown` result, use it on missing evidence. A policy assigning
   all legacy rows to a new reporting category can be explicit, but
   callers must be able to distinguish that assignment from a
   measured origin.

## Which snapshot does the proof cover?

Let `I` and `J` be the invariants, `R` the chosen observation and
continuation relation, and `P` the eligibility predicate.

* An all-state conversion supplies `m : A → B` and establishes
  `I(x) → J(m(x)) ∧ R(x,m(x))` for every x.
* A conditional conversion can take `x` and a proof of `P(x)`. Its
  theorem has both `I(x)` and `P(x)` as premises. For an executable
  check prove that every acceptance supplies the premise. If rejection
  is meant to imply impossibility, prove completeness for the stated
  class of conversions as well.
* For the actual installation one can instead exhibit a particular
  decoded x, a proposed y and checked evidence of `I(x)`, `J(y)`
  and `R(x,y)`. This can work for a single archive even with no
  reusable converter. Either route must bind x to the complete
  authoritative source and y to the image actually installed.

Take a snapshot containing 127. After it passes, a writer may append
128 or overwrite the row with 128 without changing the count.
Publishing the checked image drops that write. Converting the newer
data using the stale certificate violates its premise. A checksum,
under its own identification assumptions, can help bind bytes to
a certificate. It does not establish the range condition, the
choice of decoder or the continuing authority of those bytes.

One safe proposal is to quiesce writers and settle or transfer
outstanding work before reading. Another is to prepare from an
immutable root and compare its identity during the same atomic
operation that installs the replacement. Every relevant change must
invalidate the identity, including policy changes if policy is part
of the checked state. Prevent reuse of an old token while a check
can survive. A mismatch leaves the newer state in charge and forces
revalidation. The [etcd 3.6 transaction API](https://etcd.io/docs/v3.6/learning/api/)
illustrates atomic comparisons followed by a selected request block.
A comparison on one key cannot guard an independent writer updating
an untracked file. A third option for append-only growth proves the
checked prefix is intact, processes the entire authoritative suffix
and excludes any further gap at publication.

## Retain meaning across paths

A release number can select a catalog entry. Keep the historical
schema and decoder or a checked equivalent, its accepted input
domain, the interpretation of fields and units, and the observations
and invariants required at that boundary. Bind the archive to that
entry. Preserve the transform, evidence for any side conditions
and the correspondence for reads, requests, effects and recovery.
If old answers depend on a former producer, storing those answers
or sufficient exceptions may remove the need to execute that
producer again. A repository history may help reproduce the old
build. It cannot determine which meaning admitted a particular
record. Keeping an entire old executable is unnecessary when the
retained evidence supplies every required answer.

On a path from A through B to C, first establish `P₁(x)`, then
`P₂(m₁(x))`. The first relation must preserve what the second
requires, or the intermediate state needs an additional check.
Compose request translations, interpret answers in the reverse
direction and exhibit the actual intermediate witness for the
composite relation. Verify that it implies the advertised endpoint
contract. If two supported paths can reach different answers, record
the chosen path or prove agreement on required observations.
[Relational.compose](../../SquareKit/Relations.lean) already composes
aligned implementation and semantic maps preserving relations.
It does not supply the path's intermediate predicate, decide
unsupported paths or authorize an installation.

Reject a missing edge, failed check or unknown decoder while the
old version remains selected. Even a valid forward path need not
support rollback. If the new version accepts [2, 5] or [5, 2]
and stores only their count and sum, even a retained pre-switch
snapshot cannot distinguish the two continuations. Reinstalling
the old snapshot would erase post-switch commitments. Rollback
needs either a backward simulation for every reachable new state
or complete evidence for replay into the older representation,
with retries and effects reconciled. Otherwise fence incompatible
writes throughout the rollback window and close that window explicitly.

## Continue operating

A quiescent change may reject new work until recovery, freeze a
single owner and wait for no outstanding requests. A mixed-version
change also needs a common order of operations, visibility rules
for old readers, and an admission rule for every writer. For example,
the [Protocol Buffers proto3 guide on conditionally safe binary changes](https://protobuf.dev/programming-guides/proto3/)
explains how old readers of an integer widened to 64 bits can lose
the high bits. Restricting writers to the old range until those
readers are gone avoids that specific failure. Wire compatibility
alone gives no answer for a changed interpretation of a stored code.

For a service with pending work, include ownership, operation key
and epoch, original request, queue position, accepted result,
cancellation and receipt status, next identity and any retirement
floor. Keep the distinction between an already effective operation
and one awaiting external confirmation. Specify which principal
may invoke, retry or inspect each result after a policy change,
and whether revocation blocks a new effect, visibility of a past
reply, or both. A denied read must not turn a committed request
into a fresh one. Translate or reject old pending tokens explicitly.
The cited retry examples do not implement a general authorization
policy.

If recovery is required, select the schema, reader, data, epoch,
receipt evidence and recovery metadata together. For a counterexample,
let a record encode an elapsed duration in seconds and the new
schema in milliseconds. Persist the new tag while the old payload
is still 2. A crash gives a readable two-millisecond record instead
of the promised 2,000. Reversing the order can recover 2,000 seconds.
Either independent write order can fail. Staging an immutable image,
making all of its dependencies durable, then atomically selecting
the pair gives an old-or-new recovery argument under that storage
contract. Keep prior roots until all supported readers and recoveries
have released them. The [SQLite single-file rollback journal account,
§§3.10–3.11 and 4](https://www.sqlite.org/atomiccommit.html) gives
a different concrete argument using ordered flushes, a commit point
and recovery of interrupted writes under stated hardware assumptions.

## What the existing proofs buy

The following are inspected Lean results. Each row describes a
separate interface with its own hypotheses.

* **Accepted history.** The [storage plan](../../Applications/Durability/Storage.lean)
  represents an ordered history with at most one new append.
  [Protocol](../../Applications/Durability/Protocol.lean) separates
  writes, persistence and publication. Under the typed cell and
  atomic root rules, [step and script simulation](../../Applications/Durability/Simulation.lean)
  move concrete finite executions to the history semantics.
  [`acknowledged_client`](../../Applications/Durability/Clients.lean)
  gives membership of the exact acknowledged record in a later
  ready cache. [`partial_transfer`](../../Examples/Durability.lean)
  shows two correct local recoveries losing a joint total. The
  [encoding simulation](../../Applications/Durability/Encoding.lean)
  uses a codec round trip within one payload type.
* **Projection.** [`projection_preserves` and `synchronous_correct`](../../Applications/Durability/DiagnosticProjection.lean)
  distinguish a length-labelled prefix observation in one append-only
  generation from a read of the related ready cache. An ordered
  [relational view](../../Applications/Durability/DiagnosticRelational.lean)
  retains position and record. Projecting edges can discard occurrence
  information. [`mixed_graph_snapshot`](../../Examples/DiagnosticProjection.lean)
  combines observations that never coexisted. Two independently
  plausible projections therefore need a shared snapshot witness.
* **Backend conversion.** [Boolean delay conversion](../../Applications/FRP/MigrationPair.lean)
  checks a complementary pair and compares subsequent ticks.
  [`repeated_observations`](../../Applications/FRP/PendingMigrationSafety.lean)
  erases successful planned transfers from a business observation
  trace starting unprepared. It does not assert equality of control
  responses or resource use. The [regional refinement](../../Applications/FRP/RegionalPendingRefinement.lean)
  also keeps the source behavior fixed. These are precedents for
  preserving future computation across a change of representation.
* **Pending crash recovery.** The [frame](../../Applications/FRP/PendingCrash/Frame.lean)
  changes backend kind at migration, keeping the request meanings.
  [Runtime](../../Applications/FRP/PendingCrash/Runtime.lean) validates
  recovery and proves distinct effect identities with a
  [receipt-bearing peer](../../Applications/FRP/PendingCrash/Peer.lean).
  [Source refinement](../../Applications/FRP/PendingCrash/Refinement.lean)
  accounts for publication before local confirmation.
  [Five migration cuts and a lost-receipt control](../../Examples/PendingCrashRecovery.lean)
  show why local storage alone is insufficient.
  [Retention](../../Applications/FRP/PendingRetention/Model.lean)
  introduces a durable floor and an expired answer under explicit
  relinquishment. This changes the supported queries. It does not
  license unilateral deletion. [#540](https://github.com/VladimirMarko/conaled/issues/540)
  and [#568](https://github.com/VladimirMarko/conaled/issues/568)
  remain completed evidence. Physical peer selection belongs to
  [#581](https://github.com/VladimirMarko/conaled/issues/581).
* **Changed compiler meaning.** [`recover_iff` and `interpret`](../../Applications/Durability/History.lean)
  separate agreement on archived answers from preservation of request
  identity and fresh production under an answer translation.
  [Resolver migration](../../Examples/StyleEvolutionLog.lean) admits
  compatible snapshots or keeps exceptional answers.
  [One append](../../Examples/StyleEvolutionCases.lean) invalidates
  a passing check. [`no_capture_checker`](../../Examples/StyleRemoteCases.lean)
  rules out deciding historical retries from captures alone. For
  one fixed unique-key journal and one unknown switch,
  [`observe_cut_iff`](../../Examples/StyleSwitch.lean) isolates the
  number of disagreements before the switch as sufficient and
  distinguishing. It requires the journal and trusted alignment.
* **Publication.** [`finish_iff`](../../Examples/StylePrefix.lean)
  checks a complete capture prefix against the supplied live journal
  with aligned evidence. The [handoff](../../Examples/StyleHandoff.lean)
  preserves replies and reads under serialized ownership.
  [Snapshot banks](../../Applications/Durability/SnapshotBanks.lean)
  require ordered typed copying, exclusion during reuse and atomic
  selection. [`unsafeRetry`](../../Examples/StyleBankCases.lean)
  reinstalls a coherent earlier image and turns a replay into a
  publication. [Restart lookup](../../Examples/StyleRestart.lean)
  reads from the journal when no directory is selected. Any selected
  directory must agree with the owner at every key. A matching stamp
  alone cannot establish that agreement.

## Next experiment for the durability programme

The [two-key journal experiment](narrow-journal.md) now implements this
proposal. It checks the signed conversion, a race at each switch, the
selected image after recovery and an independent finite comparison.

Under [#225](https://github.com/VladimirMarko/conaled/issues/225),
implement one finite, executable reference and a checked narrowing
of a two-entry measurement journal. Keep the interaction and
failure vocabulary coordinated with [#196](https://github.com/VladimirMarko/conaled/issues/196).
The comparison may inform [#235](https://github.com/VladimirMarko/conaled/issues/235)
and [#36](https://github.com/VladimirMarko/conaled/issues/36) without
requiring a new common interface.

1. Start with an ordered list of at most two unique keys from
   {0, 1} in one fixed epoch. Each has one committed integer in
   {−129, −128, 0, 127, 128}. Keep the exact request as its receipt.
   Use an identity encoding for the old list and a length-framed
   reversed sequence with bounded readings for the new one. Reject
   malformed lengths, duplicate keys and out-of-domain data before
   preparing a new image. Keep one serialized owner, no pending
   attempts during installation and no external effect. The racing
   offer below finishes before the owner attempts installation, even
   when the caller loses the acknowledgment.
2. Compare against a reference with a phase and unbounded integer
   storage. A read returns the exact committed integer or absence.
   An offer at an occupied key replays an equal request or rejects
   a conflict, with no append. A fresh old-phase offer accepts every
   reading in the test domain. After switching, reject a fresh
   out-of-range offer and accept an in-range one. This change of
   admission is an explicit part of the target semantics. Record
   every reply and the final reads of both keys.
3. Prepare an immutable copy, checking the whole source and capturing
   its revision. A fresh commit advances an unbounded revision.
   Compare the revision and phase at installation, atomically
   selecting the new image and reader only on a match. Persist
   the revision with each selected state and forbid revision reuse.
   Reject a stale preparation even for an in-range append. Interrupt
   before staging completes, after staging before selection, or after
   selection before reply. Recover from the selected image. A repeated switch
   in the new phase must leave later admissions intact.
4. Enumerate the initial lists, a possible racing offer and each
   switch cut. Compare all reads, retries, conflicts and fresh offers
   through two further commands, including another switch and
   an offer cut before commitment or before acknowledgment.
   Retain a minimal trace per disagreement. Require successful
   in-range switching, unchanged selection on rejection, a replay
   after lost acknowledgment and failures of two weakened designs.
   Test unchecked stale installation and separate tag publication.
   For the latter, show a malformed frame if the representations
   cannot be confused silently.
5. Prove the validator criterion and conservation of ordered records
   on successful conversion. Prove one-step correspondence including
   recovery under the atomic selection premise, then lift it to
   arbitrary finite continuations. Test the provenance collision
   separately as an obstruction to reconstructing an exact label.
   Keep the exhaustive finite run as an independent check on the
   interpretation of the theorem.

Mixed-version writes, live pending effects, authorization changes,
physical failure injection and rollback after incompatible new
writes remain outside this experiment. Revisit them only with their
own observation and recovery contracts.
