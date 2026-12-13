# Snapshot, diagnosis and review measurements

December 2026, [base 23fadc4e](https://github.com/VladimirMarko/conaled/commit/23fadc4ee4eb2afc9fc0216e473d61decd41e261),
Linux x86-64, i9-14900HX, pinned Nix environment and Lean 4.35.0. Local wall
times include ordinary background activity. Some verification fixtures ran
concurrently. Small samples show where to investigate. They cannot establish
portable speedups. The changes concern auxiliary commands and review guidance.
Compiler inputs, scheduling, dependencies, integrity checks, policy and proof
audit remain unchanged.

## Cost of full snapshots

For a 21,472-path checkout, three warm committed `validate` calls on the same
base and candidate took 39.596–43.714 s (median 41.105). The new reader took
7.418–7.578 s (median 7.487). The latter live checkout included scoped work.
All six content identities for the committed files matched.

In a separate clean worktree three alternating old/new pairs with the
same twelve-path scope gave median candidate creation of 41.683 s
(41.509–41.854) and 9.388 s (9.356–9.438). Every comparison passed with
identical trees, entries and content identity. Comparison added about
7.85–8.13 s each, estimated from the two receipt modification times.
Combined medians were about 49.6 s (49.4–49.7) and 17.3 s (17.3–17.6).
These totals exclude build and human review.

To repeat, save a clean committed baseline with the review procedure, use a
fixed manifest and the same checkout and Git object database, and alternate
the old and new helper from outside the checkout. Time `candidate` against
that baseline followed by `compare --accepted LIVE` with each fresh receipt.
Check tree, entries and content identity. Tokens for ref ownership are unique
per capture. Keep the checkout stable and release each receipt afterwards.

Previously, collection launched Git once per path. It now fetches up to 512
distinct objects per batch. It checks each framed blob against its object
name and reuses its SHA-256 for every path with that object, retaining the
individual modes. Thus the input to the content digest is unchanged for valid
objects. A substituted loose object that used to pass now fails. All mutable
inputs still undergo both observations. Memory includes one object batch
alongside the live inventory. There is no persistent lookup cache. The
existing complete receipts use roughly 10.5 MB each here plus ownership
metadata. The earlier reader on a known-good checkout is a performance
fallback only. Investigate corrupt objects before any retry.

## Where the rest of the time goes

One real Lean fixture sequence using `CandidateWorkspace` from
`scripts/test-check-candidate.py` gave the following seconds. Total includes
workspace setup and the audit. Receipt verification is a separate command.
The fixture has B importing A and an independent C. The entrypoint imports
B and C. Counts refer to those three instrumented modules.

| Change in order | Total | Audit | Verify | Recompiled |
|---|---:|---:|---:|---|
| Empty project cache | 2.82 | .67 | .17 | A B C |
| Same commit | 1.78 | .64 | .16 | none |
| Leaf B adds two instead of one | 2.52 | .66 | .16 | B |
| A changes seven to eight | 2.91 | .68 | .17 | A B |
| B proves its value is ten | 2.55 | .69 | .17 | B |
| Proof changes from rfl to decide | 2.50 | .65 | .18 | B |
| Remove diagnostic severity flag | 1.82 | .67 | .17 | none |
| Entrypoint proves sum is 22 | 2.10 | .63 | .18 | none |
| Same integrated tree with clean build | 2.89 | .65 | .17 | A B C |

Both incremental and clean commands rejected a forbidden axiom in preflight
and a separate generated admission with suppressed warning in the real
audit. Neither produced a verifiable receipt. The public verification suites
also exercise stale outputs, missing traces, changed imports, invalid records,
locks, interrupted writes and recovery. No check is skipped on a snapshot hit.

Past #802 integrated runs illustrate the larger scale. Each row is a single
incremental check with retained artifacts, in seconds. The first two are
successive candidates before and after review corrections.

| Candidate | Source checks | Compilation | Exhaustive audit | Total |
|---|---:|---:|---:|---:|
| e5620958 | 26.98 | 11.08 | 68.79 | 109.84 |
| 7d15a64f | 26.92 | 9.08 | 67.45 | 106.38 |
| ff791109 | 25.53 | 58.02 | 63.73 | 150.14 |

Within the second audit, root processing took 62.115 s. Git blob identity
cannot establish that an audited declaration retains the same transitive
axioms. Safe reuse needs a validated mapping from actual artifacts to the
complete environment and dependency closure, including removed declarations,
changed imports and generated roots, unsafe classifications, rule changes,
options, toolchain and dependency inputs. Interrupted or inconsistent builds
must invalidate affected evidence. Keep exhaustive checks authoritative under
[#43](https://github.com/VladimirMarko/conaled/issues/43) and
[#222](https://github.com/VladimirMarko/conaled/issues/222).

For the #834 dependent proof case, exploratory separate versus paired crisp
rules gave Lean profiler elaboration totals of 1.82 versus .915 s and type
checking of 25.7 versus 12.5 s. These are single scratch observations.
Conversion was not timed separately. Do not add profiler counters to wall
time or infer how much of the result a representation change will save.

## Diagnostics

After developing against the 7d15a64f log, replayed the held-out ff791109
log through plain cat and the diagnostic wrapper three times each. The latter
returned 1,050–1,051 bytes of JSON on stdout for 1,235,236 input bytes, plus a
path on stderr. Median wall time rose from .0016 s to .096 s (.096–.100 s
wrapped). Each full replay matched byte for byte. This measures presentation
overhead and volume. It excludes Lean execution and author diagnosis time.
A short mixed failure fixture retained the location and expected type.
An unfamiliar or silent failure still requires the full record. Treat cached
input, uncached input and output token counts as separately unavailable
throughout these trials. Byte counts cannot price model usage.

See the [workflow trials](../agents/workflow-audits.md#review-and-recovery-trials)
for handoff evidence and limitations.
