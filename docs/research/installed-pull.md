# Separate installation with several callers

[Replay](../../experiments/expressions/install/replay.sh) with
`bash experiments/expressions/install/replay.sh` in the development shell.
Keep the printed directory. Its `history.json` contains the answers, reads,
per-client evidence, module builds and charges. For example, compare
`first/SelectedPull.log` with `fill/SelectedPull.log` and
`fill/InspectPull.log` with `proof/InspectPull.log`. The former shows a change
of inferred instance. The latter exposes a different proof of the same claim.

## What to publish

For #1348 the smallest useful separation was **a callable operation, a
certificate for that implementation, and an optional inspection record**.
These have different release conditions. The experiment uses the existing
[typed compilation](language-programme/projects/typedpull.md) of left-demand
filtered counters at periods two and three. All releases supply ticks in
slices [6,0,1,7] and return [(0,0),(2,3),(4,6)]. The first slice stops with
a pending left value. A caller may also supply an arbitrary list of budgets.

| Client | Imports and observation | Reuse rule |
| --- | --- | --- |
| [Abstract caller](../../experiments/expressions/install/Interface.lean) | Only Init. `play` takes an implicit Engine and returns pairs. | Equality on all budget lists suffices to replace an implementation for this observation. |
| [Installed entry](../../experiments/expressions/install/SelectedPull.lean) | [Engines](../../experiments/expressions/install/Engines.lean) packages both stack images. One local instance supplies the implicit argument. | Run with a checked installation of the selected code. Keep the exact selection for the separate saved-result and instruction probe. |
| [Certificate](../../experiments/expressions/install/CheckPull.lean) | [Proofs](../../experiments/expressions/install/Proofs.lean) projects history simulation onto ordered output at every budget history. [Review](../../experiments/expressions/install/Review.lean) normalizes a caller's twice-reversed budget list using a private lemma. | The particular entry must satisfy the proposition. A different proof can work. Recheck before certifying. |
| [Inspection](../../experiments/expressions/install/InspectPull.lean) | The entry's elaborated argument, the evidence used in the certificate, and the displayed proof of the private normalization. | A different implementation or proof can change this answer even when types and evaluations agree. Keep exact build inputs as a conservative fallback. |

`history` and `small_replay` compare both realizations with the same source
transition. Projecting away their saved cursors gives `replace_values`.
An Engine alone carries no such guarantee. Use the [reader proofs](../../experiments/expressions/install/Readers.lean)
before substituting one of these two engines. The private lemma is accessible
through the checker and has no import path from the operation. It is private
in the Lean naming sense, with its body available in this build.
The inspection compares selected syntax and dependencies. It makes no
claim that pretty printing can decide arbitrary proof identity.

## Six releases

The [route](../../experiments/expressions/install/Routes.lean) uses the
ordered query from #1268. The local name entry aliases clock. Its first
provider is base. Prepending extra records a new failed read. Retaining
only the previous declaration would miss the subsequent insertion at
extra.clock, as the [negative control](../../experiments/expressions/install/test_installation.py)
shows. Each top-level resolution here has one fixed use site. The nested
and relocated paths of #1277 and #1287 would also require the site's
current enclosing path. No source relocation occurs here.

The [experiment](../../experiments/expressions/install/history.py) compares
an installation retained through all edits with a fresh separate build at
each release. A third build concatenates the same local sources into one Lean
module in dependency order. We compare the chosen argument, actual execution,
certificate success and inspection text, allowing the private module name to
change. A failed whole build supplies no accepted artifact. The independent
entry still executes. Successful checks use Lean elaboration, kernel checking
and `#eval` with ordinary compiled module imports. This covers neither a native
linker nor declarations installed solely for logical reduction (#1157).

| Release | Changed answer or dependency | Actual incremental compilation | Clean units attempted |
| --- | --- | --- | ---: |
| first | base selects rich | All seven | 7 |
| prepend | Same answers, add absence of extra.clock | None | 7 |
| fill | extra selects compact. New argument, saved result, cost and proof dependencies | SelectedPull, CheckPull, InspectPull | 7 |
| proof | Private helper now explicitly uses transitivity. Inspection changes. | Review, CheckPull, InspectPull | 7 |
| failure | Reflexivity alone fails on a variable list. Certification and inspection unavailable. | Review fails. Retire both dependent objects. | 5 |
| recover | Same client answers as proof | Review, CheckPull, InspectPull | 7 |

The [installer](../../experiments/expressions/install/installation.py)
models a trusted single writer and a fixed toolchain, Lean search path and
external modules. It handles only these flat authored headers, one simple
import per line. Inputs appear in source order. SHA-256 identities of source,
object, diagnostics and recursively identified imports belong to the producer
in memory. The experiment assumes collision freedom and an acyclic roster.
Refresh stages run serially. No client sees a partially updated release.
The old certificate probes during refresh only measure invalidation. Each
published inspection requires valid inputs all the way to the installed
entry. Replacing a proof object or the executable by an earlier one fails
that check. Removing Review allows execution but blocks the certificate
and its inspection. Common upstream support still contains proofs,
including typed pull laws. Only the local certification layer is optional.
This test does not establish a durable package format or solve the general
provider and reduction questions in #1252, #1258 and #1272.

## Changing the observation alone

Freeze both providers. At the application boundary the proposal replaces
rich by compact. A downstream client takes the length of the result and
reads a fixed plus-two service twice before adding. It proposes sharing the
first call. The [explanation generator](../../experiments/expressions/explanation/explain.py)
from #1346 receives the actual length. It uses the #1362 log comparison
through [Receipts](../../experiments/expressions/explanation/Receipts.lean).
Lean checks the length, both calls, and the view permissions independently
of Python admission, including the two general substitutions in `client`.

| Requested observation | First disputed step | What survives |
| --- | --- | --- |
| Completed pairs and downstream sum | Neither transformation loses the value | The three pairs and sum 10. A single call returns 5. |
| Also preserve the full first interruption record and downstream ordered calls | Compact changes the stack result from nine cells to seven. Independently, sharing changes [(3,5),(3,5)] to [(3,5)]. | Rich with both calls. The value theorem remains usable. |
| Also cap the first emitted tick at 91 instructions | Rich takes 105. Compact takes 91 but already failed the record check. | No joint choice among these two. The counterexample does not exclude other implementations. |
| Return to completed values | Both permissions return | Reuse the original value proofs with exactly the same sources. |

The interruption record is the flattened first tick result including
the saved state, without a promise about physical addresses. The cap prices
one stack transition, excluding initialization, resumption and the external
service. The log concerns the downstream calls. The two observers have
separate explanations so that a failure in one does not mask the other.
`Requests.lean` regenerates claims about these fixed cases. Changing the
view does not recompile an engine. A separate clock test uses #1363's
`count_idle`. Each left action grants the engine one pull. One startup
pause changes what is visible by step two, even though moving the deadline
by the same amount recovers every answer. Logical processing steps and
instruction totals are distinct.

## Accounting

The replay reports logical actions and file sizes. The read columns count
bytes hashed by recursive installation checks, including failed and repeated
checks. They exclude compiler I/O, hashing immediately on production,
test scaffolding and consumption of saved log text after validation. Visits
count checked names including misses, with duplicate paths shared within a
single traversal. The artifact column sums current admitted local source,
object and log bytes. The last column covers the combined object alone.
Sizes here are one Captiva run. The script checks answers and rebuilds,
without requiring byte counts to be portable.

| Release | Lookup reads | Visits | Checked bytes | Clean checked bytes | Admitted bytes | Whole object |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| first | 4 | 37 | 1003072 | 1003072 | 161753 | 105320 |
| prepend | 5 | 73 | 2061066 | 1003072 | 161753 | 105320 |
| fill | 4 | 64 | 1828935 | 1021560 | 165459 | 109728 |
| proof | 0 | 67 | 1903806 | 1023120 | 165867 | 110056 |
| failure | 0 | 34 | 860580 | 375414 | 147973 | unavailable |
| recover | 0 | 46 | 1331733 | 1023120 | 165867 | 110056 |

One serialized receipt table took 2386 bytes for seven modules, 1281 for
the four surviving failure-stage modules. Old unadmitted sources and logs,
temporary builds and external modules are extra. Clean lookup reads 4, 5,
4, 4, 4, 4 table entries. The incremental comparison scans the previous
trace to decide whether to refresh and uses the fresh result on hits.
Both calculations share the one batch of fresh Lean queries. The zeros
describe avoided queries in that policy. They do not measure process time.
The code attempts 17 local compilations incrementally versus 40 clean and
six combined, with one expected failure in each strategy. Execution also
requires a fresh Lean invocation per separate release and a combined
evaluation in each successful whole compilation.

For the three distinct successful separate installations, the audit traverses
all project declarations in each isolated source directory. The final audit
also checks the lexical adapter, log lemmas and observation clients. The
temporary monolith compares elaboration and execution. The independent proof
audit targets the split form. No incremental saving is claimed on the audit.

The unchanged selection at prepend is the clearest tradeoff. Reuse removes
seven compilations while more than doubling validation reads. Keep the
ability to compile callers without loading the local certificate. Avoid
adopting repeated deep hashing as the default. A shared producer check is
worth considering where many clients rely on the same published bytes.
