# Retain rows for reading, compare inputs for retry

A [shared packet](checked-batches.md) avoids repeated name searches
during admission. A duplicate can then pay for every deep key again
when the publication owner compares records. A historical read can
pay a third time by treating its own exact rows as speculative cache
entries. Both later checks can be simplified.

**Keep the submitted rows when historical reads matter.** Use the
captured input alone to compare validated receipt payloads. Keep the
request identity check. For a read of the original request, lower the
saved results directly. For a new program, continue to repair against
its own keys. These choices assume fixed discovery and resolution
functions and trusted recovery of a ready history.

## Which equality is justified?

A [receipt](../../Applications/Durability/Publication.lean) includes
the entire input and a proof that its ordered pairs are exactly the
graph of the chosen computation on the discovered keys. Two receipts
of the same type with the same input therefore have equal rows.
Proof irrelevance accounts for their witnesses.

[Receipt.input_injective](../../Applications/Durability/Receipt.lean)
gives a decision procedure requiring only input equality, including
when there is no key or value equality procedure available.
`submitInput` passes this choice explicitly to the existing publication
algorithm. Its `submitInput_eq` theorem applies to any other decision
procedure for receipt equality, including the structural one. Decidable
proofs of the same proposition are unique. This last argument alone
would not construct the cheaper decision procedure. Injectivity does
that work.

The [compiler](../../Examples/StyleRetry.lean) still checks every
incoming packet before looking in the history. `publish_eq` preserves
the full decision and resulting log for every capture, packet, history
and interruption point. It composes with the older `deliver_eq` comparison
to chronological delivery. The following [counterexamples](../../Examples/StyleRetryCases.lean)
explain the restrictions.

* The same request identity and capture accompany a duplicate whose
  sixteenth result is wrong. It must fail admission. Replaying based
  only on request equality would silently accept the bad message.
* For a named blue use, a literal blue cache row and a named blue row
  can both satisfy the previous scan invariant. They answer the same
  input but have different keys. The stronger receipt invariant matters.
* The service is absent from the resolution keys. Changing it still
  changes the captured request and causes a conflict on the old identity.

## What to retain

There are two checked storage choices.

| Representation | Retry after successful admission | Exact historical read |
|---|---|---|
| Captures with ordered rows | Compare identities and captures | Lower saved values, report on saved lines |
| Capture journal | Same comparison | Discover and resolve from the requested capture, lower and report |

`Receipt.strip` preserves the session and request number and projects
the receipt to the capture. `captures` is a typed codec. Its decoder
reconstructs every row of every record. `submit_strip` shows that the
projection commutes with publication. The journal can therefore stay
in its smaller representation during updates. `store_history` proves
agreement on all replies in order and the final projected log for any
finite list of attempts. The executable example interrupts after
commit, refuses a truncated duplicate, replays the valid one, rejects
a conflicting capture and publishes under a fresh identity.

On a journal read `reconstruct` looks up the requested key first.
Only that record is reconstructed with the shared local producer.
`reconstruct_eq` compares this to `read` on the original history.
The latter maps the emitter over the retained values without key
discovery or resolution. `read_eq` recovers the earlier scan-based
answer, including diagnostic order and offsets. `execute_eq` and
`target_eq` retain late service binding and the portability decision.

The original compiler report is promised when an acknowledgment
occurred and the machine is ready. `read_ack` inherits that theorem
for arbitrary intervening events. `restored_read` supplies a concrete
[retained-cell](accepted-history-implementation.md) trace for every
request, including a crash interrupting recovery. It compares a
projection of the recovered history to the direct result. This is
a logical representation result. No physical journal migration or
new disk failure model is proved here. Key lookup alone cannot establish
acknowledgment. Neither lookup nor replay claims an external effect was
performed exactly once.

Even a sound receipt cannot directly answer a changed source. Shadowing
the saved blue binding with a plain one changes execution. The example
checks both the failure of using the old blocks and success of ordinary
repair. Likewise, if the producer's semantics change, decoding an old
capture with the new producer may rewrite history. Preserve the original
interpretation or prove compatibility before changing it.

## Work on a repeated scope

The [instrumented decisions](../../Examples/StyleRetryWork.lean)
compare list entries explicitly. `find_eq` relates counted identity
search to the owner's lookup. `compareSaved_iff` covers both payload
strategies. `profile_eq` proves the counted decision equals the actual
publication decision, including misses and failed admission.
`profileRead_eq` proves the counted read equals the previous report.
These are source-level comparisons. They measure neither pointer
shortcuts nor the exact evaluation order of a generated equality
instance. The profiler checks lines, then scope, theme and service.

For sixteen named uses in a 64-binding scope with the match last, start
with one record committed before a reply was lost. Both honest retries
repeat [packet validation](checked-batches.md), including 64 binding
comparisons, 64 name probes and all sixteen supplied values. The remaining work is shown below.

| Post-admission work | Identity checks | Input binding pairs | Row keys | Row binding pairs |
|---|---:|---:|---:|---:|
| Structural retry | 1 | 64 | 16 | 1,024 |
| Input-only retry | 1 | 64 | 0 | 0 |
| Service conflict | 1 | 64 | 0 | 0 |
| Bad last value | 0 | 0 | 0 | 0 |

The final row still pays for the failed packet check. Equal captures
also require examining the source, including comments. Equal structural
rows require comparing the results as well. Identity search remains
linear in the history, and a fresh append can copy its list spine.

The direct read visits one identity, emits sixteen blocks, processes
sixteen source lines and reports no issues. The previous scan compared
sixteen deep keys, or 1,024 binding pairs under structural equality.
Journal reconstruction takes 64 extra name probes with local sharing,
or 1,024 with the plain producer. The five-line shifted example visits
two identities and emits the old-spelling warning at byte 7. The
read profiler counts lowering and line work from the exact input and
row lengths, and counts actual output issues. It can traverse lists
again to report those counts. Computing positions still depends on
the rendered text. No bound on machine time follows.

Both representations retain all captured inputs and request identities.
Keeping rows adds one key and value per occurrence. A flat format can
repeat every scope in those keys, while an in-memory representation
can share the scope. Projecting away rows removes this storage but
leaves the cost of preserving the historical semantics. The journal
implementation still uses the existing packet checker on incoming
offers, which may construct rows before discarding them.

## Replay

In the [development shell](../../README.md#development-environment) run

```sh
lake build Examples.StyleRetryCases
lake env lean --stdin <<'LEAN'
import Examples.StyleRetryCases
open StyleRepair StyleRepair.Publication StyleRepair.Publication.Shared
open StyleRepair.Publication.Exact
#eval [true, false].map fun full => profile full ready ticket offer .complete
#eval profile false ready ticket corrupt .complete
#eval profile false ready (request { many with service := true }) offer .complete
#eval (profileRead ready ticket.key).2
#eval costs many
#eval (runAll store [] attempts).1
#eval profileRead two again.key
#eval (reconstruct [ticket] ticket.key).map fun r => (r.1.length, r.2)
LEAN
```
