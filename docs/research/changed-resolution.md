# A retry after a change in name resolution

A client submits two stamps, `Sé` and `x`. The uppercase stamp reads
the incoming style and triggers an old-spelling warning at byte zero.
The scope binds `x` to false and then true. The original compiler takes
the first match. A new compiler takes the last.

With incoming style true, the original program emits `[true, false]`
and the new one emits `[true, true]`. Both report exactly the same
warning. After a switch, what should the owner do with a retry?

Use **the meaning at first commit**. A request carries a session, an
identifier and a complete program capture. The first two form its key.
A committed key with equal input gets its historical answer. A different
input at that key conflicts, even when only the service bit changes.
A fresh key uses the current producer. The policy assumes a local
producer and one serialized owner. A client that wants recompilation
under today's rules must supply a fresh key.

## What changed?

The [original compiler](../../Examples/StyleCompiler.lean) uses list
lookup. The [new resolver](../../Examples/StyleEvolution.lean) searches
the tail first. `lastX_eq` compares this implementation with lookup in
the reversed scope. `current_eq` lifts that result to the ordered list
of resolutions. `execute_current` checks execution against the direct
source semantics with the reversed scope, for either incoming style.
Discovery, value interpretation, lowering and service invocation stay
fixed. These choices admit three useful conclusions.

* `same_diagnostics` proves equality of ordered diagnostics on **every**
  program. Reversing scope preserves whether a binding exists. Spelling
  depends on the source token. Neither observation distinguishes two
  successful lookups with different colors.
* `values_iff` gives an exact test for preserving all resolved values.
  When a named stamp occurs, the first and last results must agree,
  including the possibility that both fail. Unused bindings impose no
  condition. The same capture determines all the ordered query keys.
  `blocks_iff` proves that exact code equality is equivalent for this
  change. In general, lowering can fold different values together.
* Agreement on a snapshot gives no such guarantee for future source
  edits. The one-line program `Sé` passes. Appending `x` with the very
  same pair of bindings makes the program fail the compatibility check.
  Converting a historical journal promises to preserve past answers.
  New submissions follow the new producer.

## Three ways to serve old entries

The [fixed-meaning journal](exact-retry.md) retains captures and
reconstructs answers on demand. A bare capture carries no information
about the rule in force when the result was committed. In the
[checked cases](../../Examples/StyleEvolutionCases.lean),
`no_single_reader` rules out a reader of only that journal that works
for both possible single-entry histories. Both even have the same key,
source and diagnostics.

| Choice | Evidence to keep | Work on read |
| --- | --- | --- |
| Replay the old evaluator | Captures, the rule that applies to each record and implementations of those rules | Find the capture, resolve again under its rule and lower |
| Keep the chosen values | Captures and ordered resolved values, extracted from exact receipts | Find the entry and lower its values |
| Check migration | Captures admitted once against the new rule, plus any retained exceptions | Find the capture, use an exception if present, otherwise resolve under the new rule, then lower |

All choices require the ordered keys and payloads for retries, a way
to decode them, and the shared meanings of source, values, blocks,
diagnostics and service calls for the requested observations. A build
identifier alone cannot perform a lookup. If the original executable
is lost, its rule can still be implemented from a surviving specification.
For these two rules, the old calculation is first-match lookup. A
capture-only archive without enough evidence to identify the old rule
cannot in general recover the old answer. An admitted value archive
can display it without the old resolver, provided the reader and the
interpretation of those values survive. Execution still needs a compatible
runtime and service convention. No physical recovery of tools or bytes
is assumed here.

[The migration code](../../Examples/StyleEvolutionLog.lean) compares
the following paths.

1. `extract` drops the redundant query keys from admitted old rows.
   `display_eq` recovers the old report. For original entries this also
   agrees with `Exact.reconstruct_eq` using the old evaluator. The new
   book can append answers using the new producer. `historical` starts
   from an acknowledged record in a ready recovered cache and proves
   that the original report is still available after any finite stream
   of subsequent requests.
2. `migrate` takes a journal known to come from the old producer. It
   either approves those same captures for interpretation by the new
   producer or returns failure. No bytes change in this typed model.
   `migrate_iff` characterizes successful conversion by reconstruction
   of the entire ordered value archive, even entries hidden by duplicate
   keys in arbitrary test lists. `continuation` and `migrated_read`
   preserve the status stream, reconstructed book and reads at any
   prefix. These compare two owners using the **same new rule for fresh
   requests**.
3. When that check fails, `compact` can use the admitted old receipts
   to keep values only on incompatible records. The absence of an
   override authorizes the new interpretation. New records in this
   version defer resolution until read. `decode_compact`,
   `sparse_history` and `sparseRead_eq_display` show exact agreement with the
   value-retaining owner. This is a fixed new interpretation. A further
   change would have to recheck the entries without overrides.

The second path checks an old capture-only journal. The third starts
from full receipts. If only captures survive, obtaining those receipts
again requires the old rule. Running the first-to-last check on an
arbitrary untrusted archive would supply no evidence about its origin.

## What continues across the switch?

[History.send](../../Applications/Durability/History.lean) uses the
existing publication cuts. `project_history` recovers every status and
the final input history of ordinary `Publication.submit`. This projection
forgets the produced answers. `keep_history` separately proves that a
successful lookup stays unchanged. `resume` permits reconstructing a
compatible archive from captures. `interpret` allows a different answer
representation when decoding preserves requests and commutes with
production on fresh keys. It leaves room for exceptional historical
answers. These proofs apply to every finite request list.

In the example, keys 0 and 1 in session 7 were committed before the
switch. Key 0 has the one-line source. Key 1 has both stamps. The
updated owner handles these five requests in order.

| Request | Status | Effect |
| --- | --- | --- |
| Key 1 again | replayed | historical false literal |
| Key 1 with changed service | conflict | original commitment stands |
| Key 2 interrupted before commit | interrupted | key 2 still free |
| Key 2 interrupted before acknowledgment | interrupted | true literal committed |
| Key 2 again | replayed | new true literal |

The sparse owner ends with overrides `[false, true, false]` by presence.
A second test switches immediately after one old interruption. Before
commit the retry publishes under the new rule. After commit the retry
replays the old result. The caller initially received no answer in
either case. Pending uncommitted work has no reservation of old meaning.

Stop after recovery with no outstanding request. Check and install
the **same** snapshot before resuming. Checking just key 0 succeeds.
An append of key 1 before installation, even one interrupted before
acknowledgment, invalidates that approval. The
[fixed-meaning format switch](../../Applications/Durability/Upgrade.lean)
already models interrupted copying and atomic root selection. It cannot
by itself establish this new compatibility condition. These results
assume quiescence and do not implement an installation protocol. #752
covers concurrent invalidation, rollback and wider evolution contracts.
The remote [packet checker](checked-batches.md) also has its own
contract. An offer with the captured scope and last-match values fails
old content validation. This local switch leaves that boundary intact.

## Work and replay

`check` forms the list of source operations and tests membership of a
named use. With no use it inspects zero bindings. Otherwise it runs
one old search through the first match or end and one tail-first search
of the whole scope. `check_cost` and `audit_cost` give the logical
binding counts. The journal audit visits every record even after a
failure. Sixteen uses at depth 64 cost 65 probes with the first match
at the front and 128 with the first match last. The conflicting pair
costs three. This accounts separately for source traversal, one
comparison of the two lookup results per used scope and the binding
probes. It does not model allocation or elapsed time. The ordinary
new producer still resolves each named use independently on a read
from captures. Extracting or retaining an override traverses the
corresponding rows. History lookup is linear in the worst case, and
appending copies the list spine.

From the repository development shell run

```sh
lake build Examples.StyleEvolutionCases
lake env lean --stdin <<'LEAN'
import Examples.StyleEvolutionCases
open StyleRepair StyleRepair.Publication StyleRepair.Publication.Shared
open StyleRepair.Publication.Evolution
#eval (check before, check after, audit captures)
#eval (check (repeated early 16), check (repeated late 16))
#eval (execute false true (compile after), execute false true ((current after).map emit))
#eval ((migrate [prior]).isSome, (migrate captures).isSome)
#eval mixed.1
#eval (display mixed.2 newUse.key, display mixed.2 fresh.key)
#eval sparse.2.map fun e => e.payload.2.isSome
#eval (sparseRead sparse.2 newUse.key, sparseRead sparse.2 fresh.key)
#eval (interrupted .beforeCommit, interrupted .beforeAck)
LEAN
```

Expect the one-record migration to pass and the two-record migration
to fail. The two reads disagree on the literal but match across full
and sparse storage. The final interruption pair gives published true
and replayed false.
