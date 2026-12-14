# What can the compiler promise after a crash?

Two producers resolve a five-record [style program](style-repair.md).
One publishes through a local owner, loses the reply and retries from
another workspace using a new format. The owner must recognize this as the
same request. A different request using the original identity must conflict,
even if its generated code would be identical.

**Acknowledge resolution of the captured input.** Retain the program
and its ordered query and result pairs in one accepted record. Lowering,
current diagnostics and execution are separate consumers. A crash between
resolution and lowering requires no joint commit of two caches. This would
be too weak for a promise that a downstream effect had actually happened.
The [partial transfer](../../Examples/Durability.lean) demonstrates why
separate acknowledgments cannot establish one joint publication.

## From untrusted rows to an acknowledged result

In the [publication library](../../Applications/Durability/Publication.lean)
a request has a session and sequence number assigned by the owner. The
owner has an immutable capture of the input and selects the intended
producer function. A remote sender can supply arbitrary typed rows.

1. Decode with the selected reader. Reject a malformed frame. Compare
   the entire ordered key list, including length, against discovery on
   the capture. Check the actual pairs against independent recomputation.
   `admitted_iff` proves success exactly for the canonical rows and record.
   The executable stores the submitted rows with the local proof.
2. Look up the request identity. For a fresh identity, append once and
   acknowledge after commitment. For an equal record, acknowledge again
   without appending. Reject a conflicting use of the same identity.
   Producer location, format and cache actions are absent from record
   equality. The complete input, including comments and service, remains.
3. Lower retained resolution results through the original row scan. A
   historical query selects its original capture. A new compile can instead
   use the rows as candidates under fresh keys. Recompute diagnostics from
   the requested text and the full block list.

[Compiler admission](../../Examples/StylePublication.lean) uses these
decisions. `receive_spec` relates every delivery to unchanged history on
validation failure or a legal accepted-history script for the owner's
request. `receive_send` checks both producer formats. `build_correct`
uses the two row invariants to prove exact block equality even with older
sound rows. `from_saved` recovers ordered reports and all-input execution.
The current program and configuration must still be available to compile
a new request after cache loss.

The [separating cases](../../Examples/StylePublicationCases.lean) explain
why checking only one projection is inadequate. A literal blue row is
valid under the earlier cache invariant for a named blue use, despite a
different query. Admission rejects it as stale metadata. A false literal
offered for a true one carries the expected key and fails the content
check. Even agreement on all executions can hide different code. Reading
the style and branching to return the corresponding literal agree for
both styles. Their blocks differ, so the owner rejects the substitute.

## Publication and recovery

The executable decision operates at the [logical history](../../Applications/Durability/Protocol.lean)
boundary. On a fresh append the simulator offers two crash points followed
by completed recovery. Both give an interrupted reply. Existing identities
take the replay or conflict path without attempting a fresh append.

| First attempt | Records after recovery | Second producer retries | Final count |
|---|---:|---|---:|
| Crash before commit | 0 | Publish | 1 |
| Crash after commit before acknowledgment | 1 | Replay | 1 |
| Acknowledged | 1 | Replay | 1 |

Rebuilding from independently retained source is sufficient for exact
answers under fixed semantics. It cannot reconstruct commitment. The
first two histories can leave the same source and empty volatile state,
yet a conflicting retry must publish in one and fail in the other.

The connection to storage uses the existing [retained-cell model](accepted-history-implementation.md).
`lookup_ack` combines key uniqueness with survival across arbitrary
finite histories to retrieve the exact acknowledged record whenever the
machine is ready. `replay_ack` therefore returns its original report,
even after later commits. `connected` supplies an inhabited machine trace
for every request. It appends through the real layout construction,
acknowledges, crashes during recovery, restarts, recovers and retries.
The final report and post-upgrade retry are proved on that recovered
history. The executable simulator runs list decisions. Its alternatives
are checked against the abstract protocol, without claiming every simulated
schedule is a physical execution.

Assume one serialized publication owner with stable immutable cells,
fresh addresses and atomic durable root installation. A ready history
is trusted only under those assumptions and the admitted record type.
Recovery requires enough scheduled fault-free reads, and a fresh append
requires sufficient space. Arbitrary crashes need not permit progress.
There is no guarantee against rollback, local storage substitution,
a dishonest capture, loss of all copies or concurrent publication owners.
A pointwise map could serve lookup alone. The existing ordered history
also provides prefix preservation and a checked storage realization.

## What varies independently?

| Change | Required decision |
|---|---|
| Move to another workspace | Typed resolution is position-independent. No identity or trust comes from the sender. |
| Extend the opening comment | The same rows apply. A new identity gets a warning at byte 7. Retrying the old identity with changed text conflicts. Historical replay still gives byte 2. |
| Change a binding or imported theme | Rediscover each query. The theme branch skipped by the previous plain execution still changes the artifact. |
| Change the external service | Invocation code stays stable. Execution depends on the supplied service. |
| Remove runtime support for invocation | `offline` inspects both branches and refuses incompatible code. `offline_correct` proves agreement for accepted code, including unbound-source rejection. |
| Change the service convention | A legacy interpreter always returning plain disagrees with the current one on the same successfully migrated artifact. |

The [upgrade](../../Applications/Durability/Upgrade.lean) converts a
chronological list to a length-framed newest-first list. Volatile offers
can be converted without a store. Durable migration takes a stopped,
immutable history and changes representation without changing logical
records. An interrupted copy leaves the old image authoritative. A
single atomic switch selects the completed image with its reader.
`read_restarts` handles every finite sequence of these cuts.
`upgrade_complete` rules out an implementation that always stays on the old
format. The compiler retries an earlier identity and can publish another
after migration. The digit-fold client recovers 49 across a failed and a
successful upgrade. These are typed representations. A length check
can detect truncation, but cannot authenticate an image. Concurrent writes,
continued operation by old readers, rollback after new writes and safe
garbage collection of the old image require further protocols.

All producers target the same portable resolution language. Compiler
options, toolchain semantics and decoding rules are fixed here. The
output contains no native layout or platform-dependent instructions.
A different producer may compute however it chooses, since the owner
checks its entire result against the local specification. A change of
that specification requires revalidation or a compatibility proof.
This experiment provides neither provenance nor permission to load
arbitrary remote Lean objects. Production reuse remains under
[#222](https://github.com/VladimirMarko/conaled/issues/222).

## Work and replay

The counters on the actual scans give the following calls. Count source
level stage applications, without timing claims.

| Five records | Resolve | Lower |
|---|---:|---:|
| Cold, including lost disposable cache | 5 | 5 |
| Warm, only comment changed | 0 | 0 |
| Recovered, only comment changed | 0 | 5 |
| Recovered, previously skipped theme branch changed | 1 | 5 |

All builds discover five keys and construct two five-row lists. A warm
build compares five keys at each pass. A recovered build reconstructs
candidate rows and compares only the five resolution keys. Scope equality
can itself walk the binding list. Reporting still traverses all records.
For an honest delivery the producer discovers and resolves five keys.
The owner discovers the keys for the metadata check and again for the
content check, resolving all five and comparing the resulting pairs.
Even a duplicate incurs that work. History search is linear and equality can inspect entire
snapshots. Direct local replay bypasses remote admission. This approach
saves work after trusted recovery, with no first-delivery saving.

In the [development shell](../../README.md#development-environment) run

```sh
lake build Examples.StylePublicationCases
lake env lean --stdin <<'LEAN'
import Examples.StylePublicationCases
open StyleRepair StyleRepair.Publication Durability.Publication Durability.Upgrade
#eval [Cut.beforeCommit, .beforeAck, .complete].map fun c =>
  ((publish c).1, (publish c).2.length, (retry c).1, (retry c).2.length)
#eval (receive committed (request literal) substituted .complete).1
#eval (receive [] (request named) (send east literal) .complete).1
#eval [warm, build shifted warm, build shifted cold, build shifted restored,
  build imported restored].map Run.counts
#eval replay two first.key
#eval replay two again.key
#eval [false,true].map fun style =>
  execute imported.service style (build imported restored).blocks
#eval (read legacy current (migrate committed [.duringCopy, .afterSwitch])).map
  fun h => (receive h first (send west expanded) .complete).1
LEAN
```
