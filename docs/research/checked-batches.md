# Can a remote compiler result be cheaper to check?

The [first receiver](compiler-publication.md) resolved each row again
when validating an untrusted delivery. With sixteen uses of the same
name and a match at the end of a 64-binding scope, that takes 1,024
name probes. The new receiver takes 64 probes and compares 64 binding
pairs. It returns exactly the same decision and accepted history as
the original receiver on the expanded message.

**Use the sharing locally first.** The same program admits a local
implementation with just 64 probes, no remote comparison and no transfer.
Keep this format as an experiment for a consumer that already receives
results. The savings here come from repeated inputs. They give no
reason to outsource this computation just to save local work.

## A reusable decision

[Batch](../../Applications/Durability/Batch.lean) separates a typed
message from the ordered list of key and result pairs it represents.
Expansion is a function of the message alone. A sender cannot rely on
the owner to fill in the correct key or repair a result.

For a given owner capture, two observations characterize exact equality
to independent production.

1. The first projection equals the independently discovered list of
   keys, in order and with multiplicity.
2. Every pair is on the graph of the producer function.

`rows_iff` derives the characterization by mapping over the first
projection. A client supplies executable tests reflecting these two
observations. `Batch.check` tests metadata before content and on success
stores the expanded submission with its proof in the existing receipt.
It needs no general equality procedure for keys or results.
`Batch.check_eq` compares its entire outcome to the previous decision
where such procedures are available. `Batch.accepted` also gives a
direct route from an honest expansion theorem to successful admission.

For example, the [square-root client](../../Examples/StyleBatchCases.lean)
checks a proposed natural square root `a` of `n` by the two bounds
`a*a ≤ n < (a+1)*(a+1)`. It never computes a square root in the checker.
The checked family uses the [even power law](../../SquareKit/DiscreteScales.lean).
The batch for 8 and 9 that proposes 2 for both fails. No scope sharing
or assumption about the speed of multiplication enters this application.

## What the stamp compiler can share

The [packet](../../Examples/StyleBatch.lean) contains one scope, one
theme table and an ordered list of operations with explicit optional
resolution results. Expansion attaches the scope to every named use
and the table to every theme operation. This represents every honest
batch because the [compiler](../../Examples/StyleCompiler.lean)
uses one scope and looks up only `x`. Arbitrary older offers with
different scopes or tables on different rows still need the older
reader. Collapsing their metadata to one representative would erase
possible discrepancies.

The owner projects the current operations from its own lines. It
checks their order and length, then checks the table and scope only
if their operations occur. The sender emits an empty scope when
there are no named uses. An unused field cannot affect expansion,
even if the sender supplies an unrelated value. For content, the
checker looks up the first matching name once if needed and compares
every row with its expected result. Absence of a binding requires
an explicit row with a missing result.

`deliver_eq` covers arbitrary packets, captures, prior histories and
cuts by comparison to a chronological delivery. In particular, content
errors never mask later metadata errors. `deliver_spec` inherits the
accepted-history guarantee. `pack_eq` and `honest` show that the
producer always reaches the same publication decision. Admission
can succeed and publication still conflict on a reused identity.
`checked_report` connects an accepted record to the exact blocks and
ordered diagnostics after restoration. The [checked cases](../../Examples/StyleBatchCases.lean)
include the following distinctions.

* Changing only the last binding after an early match preserves the
  value and fails metadata. Reversing a literal blue use and a named
  blue use also changes the keys while preserving both values.
* A shadowed binding cannot justify a wrong second result. Dropping an
  occurrence at the same time changes the refusal to metadata. A bad
  result after an unbound name also fails, even though execution would
  already fail.
* Substitution of a branch for reading the style can preserve every
  execution and change the code. Substitution of a constant branch for
  a literal can even preserve the lowered block. Both fail content.
* A retry after a crash before commit publishes. A retry after lost
  acknowledgment replays the record. An invalid duplicate fails before
  either history lookup or acknowledgment. A changed comment can share
  the packet, conflict under the old identity and publish a warning at
  byte 7 under the new identity.
* The same rows can be delivered for a changed runtime service. A target
  without the required instruction still refuses the blocks. A different
  service convention can change execution. These are downstream checks.

The owner trusts its capture and the producer specification in its own
environment. The proofs cover finite typed messages. They do not certify
sender identity, link a run to claimed source files, authenticate bytes,
or authorize loading a Lean object. Production artifact provenance stays
with [#222](https://github.com/VladimirMarko/conaled/issues/222).

## Count the work on each side

Let `n` count all rows, `m` the named uses, `d` the bindings and `r`
the bindings through the first match, or all `d` on absence. Let
`b` be 1 for any named uses and 0 otherwise. The table describes an
honest matching response before publication.

| Route | Name probes | Scope binding pairs compared | Response bindings carried |
|---|---:|---:|---:|
| Plain local production | m r | 0 | 0 |
| Shared local production | b r | 0 | 0 |
| Old chronological admission | m r | 2 m d | m d |
| Shared admission | b r | b d | b d |
| Retrieval of a trusted receipt | 0 | 0 | 0 |

The [cost calculation](../../Examples/StyleBatchWork.lean) reads
the counters from the actual comparison and lookup functions for
the new decision. `costs_repeated` proves the formula for any positive
number of repeated uses and any scope. The old and plain local columns
are analytical counts from their definitions. A name probe tests the
character and a binding comparison checks the pair. Structural equality
is charged without pointer shortcuts. List terminators, shallow work
and transport are separate. These are logical operations, with no
wall-clock, allocation or byte estimate.

* Plain local discovery visits all lines to obtain operations and maps
  them to keys. Production maps the resolver over those keys. The
  chronological sender does the same. Its consumer discovers keys
  for metadata and again for content. It projects and compares the
  received keys, constructs the expected pairs and compares the pairs
  including keys again.
* The shared local control projects the operations once, looks for
  a named use and emits one pair per operation. `localRows_eq` proves
  equality to plain production. The honest packet producer also projects
  once, checks for named uses to select the scope and again to decide
  the lookup, then emits tagged values. Both already have the program.
  Sending an input snapshot to a remote worker would be extra.
* Each endpoint writes or reads all the response fields. Count one
  occurrence per binding in a flat representation plus framing, the
  operation tags, optional results and the two theme bits per packet
  (per theme use for the old route). An encoding with object sharing
  could also reduce the old transport cost. There is no byte codec here.
* The new owner projects the received tags and current operations, compares
  both lists and checks tag membership for theme and name. The content
  step projects the tags again, checks name membership and tests every
  supplied result. Success expands all rows. Locally attaching a scope
  to a key costs a reference. Distinct from the deep counts, these
  passes and membership tests each take at most linear work in rows.
* With a single absent name and 64 bindings, either local producer takes
  64 probes. Checking adds 64 pair comparisons. With sixteen uses and
  `x` first, the local shared producer needs just one probe. The checker
  still compares 64 binding pairs. A change in the last pair separates
  the offers. With no named uses, both deep costs vanish for the new
  decision. An oversized message can still cost its actual size to read.
  No bound on hostile input sizes or repeated failed attempts is assumed.

Publication searches request identities linearly. A fresh append can
copy the history spine. An equal retry first validates the packet
again, then compares the entire accepted record, including source,
service, scope and the expanded rows. Under structural comparison this
can add `d + m d` binding comparisons. Trusted historical lookup avoids
admission. The existing report still reconstructs candidates,
rediscovers keys and compares them (`m d` binding comparisons on a
matching input), lowers every row and computes current byte positions.
The first-delivery saving therefore need not survive full replay.
Exact-receipt equality and exact-input reporting deserve separate
optimizations. A changed program still needs repair or reconstruction.

## Replay

In the [development shell](../../README.md#development-environment) run

```sh
lake build Examples.StyleBatchCases
lake env lean --stdin <<'LEAN'
import Examples.StyleBatchCases
open StyleRepair StyleRepair.Publication StyleRepair.Publication.Shared
#eval [early, late, absent].map fun s => costs (repeated s 16)
#eval costs (repeated absent 1)
#eval owner (repeated early 1) (pack (repeated stale 1))
#eval answer shadowed wrongSecond
#eval answer shadowed { wrongSecond with rows := wrongSecond.rows.tail }
#eval let p := repeated late 16
      let q := request p
      let w := pack p
      let h := (deliver [] q w .beforeAck).2
      ((deliver h q w .complete).1, (replay h q.key).map fun r => (r.1.length, r.2))
#eval replay (deliver committed again packet .complete).2 again.key
LEAN
```
