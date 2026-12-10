# Targeted realization adoption costs and full-sort reuse

## Decision

Use the selected executable route for **eligible nested-closure clients** when
it replaces handwritten runtime terms and their correspondence proofs. Keep
staged exact-composition and complete-budget adapters optional. Retain the
existing direct interfaces elsewhere. **No general speed or allocation claim,
production migration or new optimization follows from this trial.**

This report addresses [#795's owner-approved revised acceptance](https://github.com/VladimirMarko/conaled/issues/795)
of 2026-12-08. It supersedes the original broad matrix as a completion target,
not as a record of what was attempted. Protocols and original samples remain
unchanged. Exact-candidate validation and independent Standards/Spec review
passed; [the publication receipt](https://github.com/VladimirMarko/conaled/issues/795#issuecomment-7527640944)
records acceptance at `251b0bab`. [Evidence.md](Evidence.md) identifies receipts.

| Boundary | Recommendation | Eligibility and rollback |
|---|---|---|
| H: nested executable closures | **Adopt, bounded by capability and maintenance need** | Use the existing generic compiler with a supplied exact primitive bridge. Preserve exact tags and full off-image semantics. Keep the original logical model/correspondence. A caller without that executable capability is outside this recommendation. Revert its selected facade to the old explicit runtime/correspondence route if needed. |
| D: exact composition | **Optional** | Useful when selected composition/recovery removes caller bookkeeping. A capable direct bridge remains viable. Do not infer faster composition; erased deep composition regressed in this trial. |
| M: complete-budget transfer | **Optional** | Use the published budget-transfer law when it replaces a local reusable bridge. Preserve all-tail code/value correctness and the complete supplied model budget. Direct code remains preferable when no packaged capability is needed. |
| R/T/P/S/Q and ordinary first-order clients | **Retain** | Accepted #794 contracts show no general recurring-work reduction. Preserve the direct relational compiler, exact parser witnesses and complete raw first-on-ties winners. |
| Full sorted-output clients | **Retain sort-once** | Need the head **and complete stable sorted sequence**. Selection alone is not a substitute; select-then-sort showed no setup benefit in the completed small blocks. |
| Head-only selection | **Workload-specific choice** | Keep both old and cached selectors available. Expensive singleton regression, tied inputs, censored large cases and resolution limits prevent a universal cached-selection claim. Algorithm benefits are not representation benefits. |

These are recommendations under the revised scope, not claims that missing
original performance gates passed.

The [accepted #811 caller guidance](../../docs/realization-callers.md) already
adopts #794's bounded capability/author findings. This cost report supplements
that guidance; #795 publication acceptance is supplied by its tracker receipt,
not by this report.

### Scoped follow-up disposition

The separately delivered #809 covers persisted typed closures; #810 covers
selector score-closure optimization. Neither was implemented by this trial.
[#812](https://github.com/VladimirMarko/conaled/issues/812)
completed the expensive-singleton follow-up: avoid scoring at lengths zero and one,
preserving exact raw-winner/first-on-ties behavior for arbitrary keys and decoders.
Its revised tariff and compatible API/resource route are distinct from #810's
unchanged n-score tariff. This follow-up was not a completion gate for #795
and is not a claimed speedup.
Deep erased composition remains a reason to retain the direct route; without
a concrete consumer requiring that representation, it does not justify a new
wrapper-optimization campaign. Full-sort reuse needs no optimization follow-up.

## H: executable route, actual costs and limits

The accepted #794 H pair supplies the strongest maintenance evidence: its
baseline maintains two handwritten runtime terms and correspondence proofs,
one per source; its candidate uses generic executable compilation with the
same supplied primitive bridge. That is concrete duplicate maintenance surface,
not a measured author-time saving or a lower bound on every possible baseline.
The pair retains each full original model and corresponding applied observations;
unlike complete function types are not silently identified.

`Trial.Bridge` uses a serious executable old baseline: a computable primitive
package proved to agree with the choice-presented meaning. The new route uses
`RecursiveCarrierComparison.bridgePrimitives` and
`ExecutableSquareCompiler.compileRealization`; the old route uses
`SquareCompiler.target` and the original compiler. Both perform capture, twice
and application on the same tagged arithmetic. `capture_full` states the full
logical comparison; `capture_exact` preserves both tag values and complete
results. Logical `forward`/`backward` are proof operations, not timed adapters.

Arbitrary decoders and off-image mathematical behavior remain part of the
published generic contracts and #794 eligibility checks. The timed arithmetic
fixture is one concrete instance, not performance evidence for every decoder.
Equality after decoding does not imply raw-record recovery or full logical
recovery from machine data alone.

Measured candidate: `4ebd924230f67427b6380e44e60e746c958c02ad`, prepared-v4.
Each row has nine recorded paired repetitions following common-arm calibration:

| Capture | Setup batch | Old median ms | New median ms | Paired new/old median [descriptive 95% interval] |
|---|---:|---:|---:|---|
| 0 | 1000000 | 833.974 | 450.204 | 0.541 [0.392,0.691] |
| 1 | 100000 | 16.117 | 11.147 | 0.635 [0.221,0.908] |
| 7 | 1000000 | 712.959 | 409.372 | 0.635 [0.311,0.686] |

These setup comparisons pass the original local benefit gate. For 100000
retained applications, paired ratios are 1.013, 1.060 and 1.009; every interval
includes one. There is **no established application speedup**. Setup includes
construction/capture and common retained-array/IORef work. Do not compare unlike
batch counts across rows or pool #794 runners with different sharing schedules.

Both matched carrier compile fixtures passed proof, isolated audit, interpreted
output and native output checks. Each generated caller C file is 7970 bytes
and object is 12432 bytes. Linked products are 133487968 bytes old and
133466544 bytes new, with large common dependencies. These are recorded sizes,
not repeated compile-time/RSS or dynamic allocation measurements. Equal caller
sizes do not establish equal transitive costs.

Generated-code inspection follows actual compiler/callback paths: generic
compilers can still construct computable semantic closures. Selected projection
does not prove those allocations disappear. Native inspection confirms surviving
allocation paths in the relational baseline; static sites are not dynamic counts
or proof that retained environments are unnecessary. No allocation, retained-byte
or whole-library compile saving is claimed. Those missing quantities do not
block the revised capability/maintenance recommendation.

## Full-sort reuse: existing small blocks suffice

Both arms produce the same head and complete stable descending sequence.
`sort` sorts and reads its head; `select-sort` selects, then also sorts.
Construction retains pairs; application repeatedly observes each head and
consumes its full sequence. Independent full-output checks passed before timing.

Eight complete blocks at n=16/256 cover increasing, decreasing, tied and mixed
inputs, cheap/expensive keys, small/big integers and 1/16/256 queries per pair.
They contain 150 pilots, 32 warmups and 144 recorded samples: 16 complete cells.
The original n=4096 extension was interrupted and remains incomplete.

All eight setup comparisons are resolved; select-sort passes no setup benefit
gate. Four exceed the original 10% median regression budget:

| Case | Select-sort / sort ratio of setup medians | Paired median [descriptive 95% interval] |
|---|---:|---|
| n=16 decreasing, cheap/big | 1.724 | 1.703 [1.533,1.884] |
| n=16 tied, expensive/small | 1.935 | 1.954 [1.882,2.006] |
| n=16 mixed, expensive/big | 1.155 | 1.178 [1.099,1.200] |
| n=256 tied, expensive/big | 1.983 | 1.964 [1.949,2.017] |

Only two retained-query blocks are resolved; neither establishes a speed benefit.
The other six are below the original 10-ms threshold and are not ranked.
These results support retaining sorting for this full-output contract. They
neither prove sorting universally optimal nor supply the missing large result.

## Two reversible maintenance trials

`Trial.lean` keeps old clients and selected facades in isolated code:

| Client | Change/setup inventory | Recurring obligations and rollback |
|---|---|---|
| Typed stack generation | Three generic facades, one changed isolated acquisition call; original compiler retained | Primitive/model change supplies fresh agreement, preserves arbitrary tails and recovers the full changed specification. Source change reuses the generic compiler law. No duplicate bytecode compiler. |
| Relational interval capture | Three generic facades, one changed retained-client call; original direct compiler retained | Primitive change supplies its enclosure hypothesis; source change recovers the complete square. Preserve all-related-input enclosure and both interval endpoints, without an exact decoder or stronger premise. No duplicate interval compiler. |

Both remain within the preset three-adapter/two-call-site budget. Rollback removes
the experiment; no production interface or caller was edited. Primitive/source
changes preserve full-model recovery, not just one execution example.

The supplemental checked [budget proof](MaintenanceBudget.lean) contrasts one general baseline transfer
lemma with the library's existing `CodeRealization.cost_le`. It does not save
one new proof per source: the baseline can reuse its lemma. Task-specific value
and count proofs remain in both routes. Attempts hitting the default heartbeat
limit and subsequent structural count-law repairs are retained. Original Trial
coercion/recovery repairs and compile-fixture transparency failures also remain
in the evidence. No author-time or token-cost saving was measured; scheduling,
hibernation and setup are not counted as productive author time.

## Evidence disposition and revised limits

All records retain original identities: v1 short 451; v2 representation 787,
selection-small 1205, selection-large 605; partial reuse 326. Large selection
contains nine first process timeouts and 117 policy-unavailable repeats. The
120-second cap covers startup, first use and the repeated batch, not one call.
No numeric speed ratio or per-call lower bound is inferred from censoring.
Keep the expensive-singleton cached regression and every resolution exclusion.

At 14:36:05 UTC the guard requested hibernation after an ACPI-platform 95°C
report. The user manually forced a restart after the screen went blank;
completed hibernation is not established. The last durable reuse sample ended
14:35:03 UTC; the next n=4096 pilot has no completed result.

Earlier windows have periodic high-temperature reports. Completed timings remain
descriptive under recorded desktop/host conditions, with possible thermal
confounding and unverified frequency stability. Temperature alone does not prove
throttling or invalidate them. Guard mitigation is disabled. A new-boot package
thermal counter increase supports hardware limiting in that boot, not attribution
or slowdown in prior samples. No blanket rerun is required.

**Outside revised completion scope:** finishing the n=4096 reuse extension,
10 isolated key/decoder cells, 124-cell comparative allocation profile,
54 planned stack records and 28-fixture/four-phase repeated compile profile.
They remain unmeasured/incomplete. Allocation controls, modeled counts and
compile-fixture correctness preparation are not substitutes for those measurements.
Original protocols and abandoned plans remain reproducible historical evidence.

No new measurement is needed for the bounded recommendations above. Acceptance
included exact final-source/artifact correspondence, applicable validation and
independent review against the amended issue, as recorded in the publication
receipt above. The benchmark
hold remains; no host changes or automatic restart are authorized.
