# Prospective compile profile for #795 v2

No compile timing has been collected. This fixes the remaining fixture inventory
described in Protocol v2. The 28 sources in `compile-probes-v3/fixtures.json` are
the measured inputs; their source hashes are part of the freeze receipt.

| Group | Arms | Fixtures |
|---|---|---:|
| Typed stack sources, depths 8 and 128 | direct, erased, indexed, original | 8 |
| Captured interval, retained twice application | direct, erased, indexed | 3 |
| Sort/head with runtime key/decoder | direct, erased, indexed | 3 |
| Source-unrolled increment composition, depths 0,8,32,128 | direct, erased, indexed | 12 |
| Admitted recursive capture/twice/application | old enriched, supplied bridge | 2 |

Every fixture imports the identical Trial module and uses the same primitive
behavior and complete observation within its group. The stack contract retains
tail 99. Interval endpoints, selected record/tag and bridge Boolean tag are
checked independently. Composition has a per-node equality proof for every arm,
then a final equality to `Interval.directChain n`. It is a compile-growth probe,
not a relabeling of the runtime-deferred composition workload.

All 28 fixtures passed Lean proof checking and interpreted expected outputs.
Isolated transitive audits and native checks must also pass before measurement.
The default 200,000 heartbeat budget remains; all fixtures set maxRecDepth=4096
and the same two local backward-transparency options.

Preserve the preparation failures:

* V1's stack depth-128 erased whole-expression `rfl` reached the heartbeat limit.
  Reusing the existing `erased_eq_direct` theorem passed in v2.
* V2's depth-32/128 erased/indexed whole-expression `rfl` proofs reached that
  limit. V3 supplies incremental node proofs for all composition arms. All pass.

These are authoring/proof-transparency observations, not timed samples. The
repaired fixture profile is prospective and does not erase that burden.

## Measurements

For each group and each phase, rotate arm order across two warmups and nine
recorded repetitions. Each phase is a fresh, separately bounded process:

1. Lean elaboration/proof checking without `-c` or output `-o`.
2. Lean with `-c` and `-o`, including elaboration/proof checking.
3. `leanc -O2 -c` on that fixture's pinned, prechecked C.
4. `leanc -O2` link using its pinned, prechecked object and the shared private
   dependency objects from prepared-v4, excluding the runtime harness Main.o.

No subtraction estimates a pure code-generation time. Native phases use
prechecked inputs, not incidental output from an interrupted earlier phase.
Record process wall time before hashing outputs, GNU-time peak RSS, C/object/
executable bytes and hashes, stdout/stderr and exact commands. Preserve the
prepared C/object/executable and final measured outputs; receipts identify every
repetition's output, including any difference. Process startup is included in
these process measurements and never called application runtime.

Apply the v2 120-second/8-GiB limit and first-failure policy to each
fixture/phase. After its first failure, record remaining repetitions unavailable.
Other arms and phases still run against their own pinned prechecked inputs.
Partial windows resume with the same order. Require nine valid paired
repetitions for a gate; use v1 median/MAD/min/max, seed-795 bootstrap and the
unchanged 20% compilation/RSS/artifact regression budget. Retain all failures,
resolution limits and suspicious context for review. Suspension invalidates a
sample and ends the window.

The 28×4×11 inventory is 1,232 planned processes. Initial scheduling estimate:
15–30 minutes in resumable windows; no measured duration claim. Context and
identity checks are preparation and are outside individual process intervals.

## Scope of the costs

These are incremental caller costs against a shared compiled library. All
fixtures reuse the same imported native closure, which includes both
presentations. The shared library build is recorded as preparation, not charged
once per caller or presented as application runtime. C/object sizes expose local
fixture growth; the large common executable can hide a local increase and cannot
establish per-arm transitive-library savings. Report both absolute sizes and
local ratios. The carrier fixtures delegate to the already compiled bridge
wrappers; they measure caller compilation, not rebuilding the bridge library.

Source-unrolled composition and the cost of its equality proofs are intentionally
included together in the Lean phases. Their exact split is unavailable without
another prospective profile; do not infer it from line counts or subtraction.
The generic runtime benchmark and generated/native code inspection supply
separate evidence about actual generic compiler calls and retained closures.
