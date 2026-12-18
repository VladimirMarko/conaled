# Which serial order survives composition?

Keep the permutation when certifying an execution. Two components can each
satisfy strict serializability while their joint observations have no serial
explanation. [The checked example](../../Examples/Transactional.lean) starts
with two false bits. Transaction A writes the first and reports the second.
B writes the second and reports the first. Both write true.

| Report by A | Report by B | Final bits | Possible orders during overlap |
|---|---|---|---|
| false | false | true, true | none |
| false | true | true, true | A then B |
| hidden | hidden | true, true | both for the write-only observer |

In `stale`, each reads the initial snapshot and applies its patch to the
current store. No write is lost. On the first bit B must precede A to see
false, while on the second A must precede B. The two local witnesses in
`isolated` cannot be pasted. In `blind` an ordinary client applies individual
writes without consulting reads or relying on isolation. It can explain
the endpoint either way. This says nothing about intermediate exposures.

## The observer and the proof

[Transaction](../../Applications/Durability/Transaction.lean) uses the
interaction library's relational interpretation of finite scripts.
The history lists distinct keys with outcomes and closed time intervals.
Only listed keys count. Pending finish times are bookkeeping cutoffs.
For the transactional client the observer sees each committed key's
recorded read and answer and the final store. Abort and unfinished work expose no result or store change.
There is no guarantee about what an aborted attempt read, or opacity for
an observer of tentative state. A recovered commit awaiting acknowledgment
already counts as committed.

A serial witness uses every committed identity exactly once and checks
the supplied action at every step. The write-only action ignores reads.
For the transactional client, `Client.spec` reads the preceding store
afresh and derives the reply and patch. Strict order also preserves every
finish strictly before another start. Touching intervals can overlap.
In `late`, separating A before B leaves the first component serializable
but rules out its only order under real time.

One admission policy permits arbitrary overlapping private preparation.
At a single atomic publication the read must still match and the answer
must be correct. Other commits may have changed fields outside that read.
The write function may use the current store. The whole public patch is
one transition, so a partial write is invisible by construction. Failure
atomicity for private aborts follows from identity steps. These assumptions
need justification in any finer implementation. With the input list in
nondecreasing finish order, `Client.strict` validates every such execution
by filtering the list. `validated` includes both an abort and a pending key.

Compare [local rollback](../../SquareKit/RetainedException.lean).
On failure `Run.handle .undo` gives the handler the entry local state and
the updated operation state. Here the tentative patch is private and has
never touched the public store. The abort status remains in the history,
but the committed observer excludes the tentative state and any retained
operation evidence. Only that projection justifies skipping the attempt.
A handler publishing retained evidence would require a richer action.

For disjoint state components with the same keys, outcomes and intervals,
`compatible` equates legality of the product with legality of both projections
**at the same order**. Strict precedence is then a single shared test.
The proof pairs intermediate states at each key. A stronger joint rule
needs a further legality proof. For instance `incompatible` forbids both
bits being true, invalidating the agreed order. The simulation in `hide`
must carry every related step and preserve the specified endpoint view.
In `projected` this transports the corrected order through removal of the
second field and all read reports. The product and hiding steps leave the
key list unchanged, so any real-time proof on that list remains applicable.

## Recovery boundary

`recovered_order` uses the [existing execution](../../Examples/Durability.lean)
with acknowledgment, checkpoint, crash, recovery and an appended second
record. Starting from a related empty history, `durable` uses
[script simulation](../../Applications/Durability/Simulation.lean) and the
[committed record projection](../../Applications/Durability/DiagnosticProjection.lean)
to retain the precise sequence of keys. The caller supplies legality for
**that** sequence. The example uses record keys as identities only. The
numeric payloads encode neither reads nor replies. The very same storage
execution admits the corrected interpretation and cannot justify the stale
reports. A deployment must bind payloads to observations, implement atomic
publication, and separately prove persistence, retry and acknowledgment
laws for its failures. The existing protocol distinguishes a crash after
commit with lost acknowledgment from a premature acknowledgment.

This isolates the mathematical requirement in #1364 from protocol comparison
in #754, relational invariants in #755, interaction and recovery work in
#196 and #225, and physical persistence in
#581. Neither convergence nor causal delivery supplies the missing read
laws. No scheduler, progress result or physical storage guarantee follows.
