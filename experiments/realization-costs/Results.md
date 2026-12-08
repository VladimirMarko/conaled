# #795 preparation and pending results

**Historical checkpoint.** This file preserves the preparation and original
short-run account at the measured snapshot. Later results and the owner-approved
decision-focused scope are summarized in [Decision.md](Decision.md), with
receipts and reproduction identities in [Evidence.md](Evidence.md). Statements
below about pending work describe that checkpoint, not current completion gates.

No performance recommendation is accepted. Protocol v1 was frozen before
measurement. Root granted a short window on 2026-12-08; the partial run below
completed without a supported speed-benefit claim. Full acceptance remains pending.

## Reproduction

From the repository root in the development shell:

```sh
python3 experiments/realization-costs/run.py prepare /tmp/opencode/realization-costs-new
python3 experiments/realization-costs/check.py \
  /tmp/opencode/realization-costs-new /tmp/opencode/realization-costs-checks-new
python3 experiments/realization-costs/secondary.py run \
  /tmp/opencode/realization-costs-new /tmp/opencode/realization-costs-representations \
  --section representations --receipt EXACT_CANDIDATE_RECEIPT \
  --window ROOT_AUTHORIZATION --seconds 1200
```

Preparation requires a new directory. It builds private native objects, checks
the isolated module's transitive axioms, records commands and hashes, and never
collects performance samples. The correctness mode disables application clocks.
The secondary runner verifies the successful candidate receipt against current
source and prepared artifacts. Repeating the same command in a newly authorized
window resumes pending cells without duplicating completed samples. Other
sections are `selection-small`, `selection-large`, `reuse`, and `components`;
`--mode allocation` runs the separate fixed-batch small-allocation profile.
`test_secondary.py` checks timeout skipping and resume with synthetic data.

Protocol v1's short profile remains partial evidence at its original candidate.
The current executable contains additional capabilities and is not the original
short-run binary. Protocol v2 prospectively replaces the unrun exhaustive
Cartesian extension with 194 cells in 55 blocks. It preserves every algorithm
on each selected input, through n=65,536, and documents omitted interactions.
First failures remain evidence and subsequent repeats are explicitly unavailable.
All v1 mathematical, maintenance and decision gates still apply.

Compile fixtures are generated with `probes.py generate OUTPUT`, checked with
`probes.py check OUTPUT --artifacts ARTIFACTS`, and compiled/linked with
`compile.py prepare ARTIFACTS OUTPUT`. `Compile-profile.md` fixes 28 fixtures and
four separately measured processes; `compile.py measure` requires an exact
receipt, root window and separate output directory. These are incremental
caller compilation costs with shared dependencies, not full-library or
application-runtime measurements. `controls.py counts` executes modeled counts;
`controls.py stack` requires a window and sets/reports the child stack limit
and `LEAN_MAIN_USE_THREAD=0`.

## Resumed preparation

The incorporated base is `0801dd2d44cca226a67ffd3d84098dc719f13364`, including
accepted #808. The frozen v2 manifest, protocol hashes and successful baseline
receipt are in the external #795 record. The prepared native harness contains
1,031 C translation units; its source and artifact identities are separate from
all original short samples. No v2 timing results are available yet.

The isolated Trial audit now covers 132 safe declarations. New generic selector
contracts retain arbitrary runtime keys and decoders and equate complete raw
records across all five arms. The old/new higher-order fixture uses a supplied
computable primitive package with the same tagged arithmetic. Its full capture
equality is proved through the logical recursive comparison; actual execution
calls the admitted old/new capture/twice/application routes, not the logical
conversion itself. Both Boolean tag values have checked examples.

Original relational, sorting and recursive-carrier proof/guarded execution
checks passed, as did stack/recursive compiler rejection checks. One negative
replay first lacked an existing module's build artifact; its dependency build
and retry passed. The failed preparation log is retained.

All 28 compile fixtures pass proofs, interpreted expected outputs and isolated
transitive audits. Preparation exposed proof-transparency costs: a depth-128
erased stack whole-expression `rfl` exceeded the default 200,000 heartbeats;
reusing its existing equality theorem passed. Depth-32/128 erased/indexed
composition `rfl` checks also exceeded that limit. Incremental per-node equality
proofs, applied uniformly to all composition arms, passed without raising it.
These attempts are retained in `compile-probes-v1/`, `v2/` and `v3/`; they are
authoring evidence, not measured compile times or recurring caller-time savings.

The capture loop's emitted C calls the generic compiler for the captured source
and the common direct twice source on each iteration, despite partial bindings
outside the loop in Lean. Setup therefore includes those calls, capture,
composition and shared array/IORef work. Scoped allocation-counter runs and
native inspection remain separate evidence; static C sites are not counts.

## Bounded migrations

`Trial.lean` keeps both original clients and migrated facades. Rollback removes
the isolated experiment; no production entrypoint, theorem or caller is edited.

| Client | Setup and changed call sites | Recurring maintenance checks |
|---|---|---|
| Typed stack generation | Three generic facade declarations (`direct`, `erased`, `indexed`), plus the original compiler baseline. One isolated client changes code acquisition from `direct` to `erased`. No duplicate bytecode compiler. | `changed_primitive` reuses `compileCode_correct` for an arbitrary shift interpreter, every source and arbitrary stack tail. `changed_source` reuses the existing let-bound source and its correctness theorem. `client_rollback` is definitional equality. |
| Captured relational interval function | Three generic facade declarations. One isolated retained client changes `runDirect` to `runSelected`. No duplicate interval/compiler implementation. | `changed_primitive` supplies a represented arbitrary interval shift with its enclosure hypothesis. `changed_source` uses the generic facade for `fourthPower`. The original all-related-input enclosure theorem proves `migrated_contains`; `client_rollback` is definitional equality. |

Each trial has one changed isolated client call site and two maintenance
scenarios. Each primitive scenario needs one preservation proof; source changes
reuse one existing correctness theorem. This is implementer evidence, not #794's
held-out author evidence. Author elapsed time and token cost were not measured.
The bridge setup and facade inventory are not a productivity estimate.

The follow-up contract check distinguishes changing an executable interpreter
from changing the erased model. Stack's `changed_model_recovery` rebuilds and
recovers the complete certificate for `changedMeaning k`;
`changed_model_execution` uses one primitive agreement proof and the existing
generic compiler theorem. `changed_indexed_model` identifies the whole indexed
and erased realizations. With shift 3, two increments take 7 to 13 while keeping
tail 99. The old shift-1 model is not silently reused as the new specification.

Interval's `changed_model_recovery` recovers both maps and the original
all-related-input enclosure for the changed shift. `changed_source_recovery`
recovers the complete original `fourthPower` square after the source change.
These checks add no runtime adapter or algorithm. Their first focused check
passed, and the isolated audit increased from 86 to 95 safe declarations.
Emitted Trial C is byte-identical before and after these proof additions.

The three generic facade declarations per family remain within the preset
adapter budget. One facade call changes per migrated client. Primitive meaning
changes require fresh primitive evidence in both the old and new routes; the
generic recovery/comparison checks add five named theorems across the two
families, plus one primitive agreement theorem and one concrete changed-output
case. This extra proof surface is maintained by this experiment, not imposed on
production callers. It has not demonstrated lower recurring maintenance cost.

Both namespaces inherit the same two local backward-transparency options used
by the existing clients. They are not required changes to repository defaults.
The first Trial compilation exposed an erased-value simplification obligation,
two tactic-indentation errors, a recovery proof needing explicit `Erased.out_mk`,
and a Nat/Int coercion error. The second attempt retained only that coercion
error. The third passed. These are retained in `795/trial-attempt-{1,2,3}.log`.
The first Main emission needed concrete `Inhabited` instances for benchmark
array fallback access and explicit coercions; the second passed. The first
isolated audit driver needed an explicit `Nat` annotation for its counter.
These harness repairs do not establish recurring library caller cost.

## Contracts checked by the new formal module

The first-order source has mathematical value `x+n`; its old, erased and indexed
paths return identical typed code. `arbitrary_tail` preserves an arbitrary tail,
and the concrete case retains `99`. `original_eq_direct` reuses the existing
semantic-independence theorem, rather than asserting compiler erasure.

The interval facades use the same source and primitive package. They compare
complete interval results, not only membership of one chosen point. The retained
client encloses `(x*x+c)*(x*x+c)+c` for every related captured/input point. The
chain comparison covers every depth; `chain_recovery` retains the whole model.
Its concrete captured result is `[-5,38]`.

Selection comparison fixes the sorting algorithm for the three presentation
arms. `select_eq_direct` separately reuses the proved algorithm replacement.
The tagged tie example selects `(15,17)` ahead of `(15,99)`; the empty case
returns `none`. The nonidentity decoder discards the tag and subtracts ten.
No injectivity, record equality or recovery from decoded keys is assumed.

The retained #796 controls distinguish exact recursive conversion, equality of
decoded semantic functions and application-only relatedness, including off-image
behavior. Only the explicitly supplied primitive bridge is executed. Logical
`forward` and `backward` remain proof operations.

## Runtime evidence still required

Generated C for `compileCode` calls the original certified compiler before
projecting code. `Certified.comp` builds code and semantic closures; its code
closure captures the two whole certificates. The relational compiler constructs
a semantic evaluator closure with the source term and primitive meaning among
six fixed arguments. Direct, erased and indexed interval facades all reach that
compiler. Thus neither adapter removes those generic setup paths in emitted C.
This does not count dynamic allocations or establish native optimizer behavior.
The complete bodies and input hashes are retained in the external review record.

The emitted composition constructors retain the remaining depth in a closure.
Their application bodies recursively construct/project the next packaged
function; the direct body recurses directly on the depth. Erased emits a
one-field wrapper as well as the closure; indexed emits the closure. These are
actual code-path differences worth testing, not measured allocation counts.
The current setup interval therefore does not prebuild a complete depth-sized
closure chain. A fully retained-chain workload would be a separate, proved arm.

Compile-process time/RSS, elaboration-only versus C emission, separate key/decoder
costs, dynamic allocation, continuation space and #796 timed capture/application
are not yet measured. The current driver executes #796 correctness controls.
The short run cannot fill these omissions. Runtime process RSS from GNU time
includes startup, input construction and output; it is not allocated bytes.

## Short partial measurement

Measured snapshot: `5ba2e9566f055472101fb3857945bbb29b92886d`.
The subsequent maintenance proofs do not change its emitted Trial C.
The run took place from 09:43:46.608218 to 09:44:03.899230 UTC on 2026-12-08.
That 17.29-second interval is harness elapsed time, including startup and
analysis, not application runtime. The native executable SHA256 is
`753da24ef429b076d2e269a18e63e9ce82a0928a98c0e8d4e3759a2d775fc6b9`.

All 41 cells passed independent output checks, with nine recorded repetitions
after two warmups: 369 recorded samples. No process failed or spanned a detected
suspension. Of 66 setup/application metric cells, 60 fell below the preset 10 ms
resolution threshold. No ranking follows from those cells.

For the six longer application cells, medians in milliseconds for 10,000
applications were:

| Workload | Direct | Erased | Indexed |
|---|---:|---:|---:|
| Composition depth 8 | 14.3541 | 15.4770 | 16.1799 |
| Captured `[1,2]` interval | 21.5690 | 19.0621 | 18.6889 |

All four paired descriptive 95% ratio intervals include one. They are respectively
[0.8286, 1.4298] and [0.9978, 1.2373] for composition's erased/direct and
indexed/direct ratios, and [0.7860, 1.1268] and [0.7890, 1.3063] for capture.
No speed-benefit gate passes. Composition also fails the preset 1.20 upper-bound
adoption budget. Retain the baselines and refine the trial.

Process RSS ranged from 74,576 to 76,692 KiB, including startup and output.
The combined executable is 133,551,560 bytes; Trial C is 53,544 bytes and Main C
181,856 bytes. These combined sizes cannot establish per-arm savings.

The external `795` record retains `short-results.md`, `short-summary.json`,
clock/process context, artifact identities and all raw data under `prepared-v3`.
Full-sort outputs were compared before timing. Selection timings are first-use
calls in fresh processes; warmups do not remove each process's lazy initialization.
They are all resolution-limited. Preserve these primary results when collecting
longer secondary batches.

## Pending per-family decisions

| Family | Current disposition | Evidence needed |
|---|---|---|
| First-order generation | Refine trial; retain existing APIs | Longer batches and remaining depths, compile costs, dynamic allocation, #794 recommendation. Short native checks and emitted semantic-route inspection passed. |
| Relational higher-order capture | Refine trial; retain direct relational compiler | Longer setup batches, other captured inputs, environment liveness and compile/allocation evidence. Partial native results passed; timing variability prevents a benefit claim. |
| Composition depth | Refine trial | Remaining depths, longer setup batches, construction-schedule comparison and staged generated-code/compile-growth costs. |
| Recursive carrier bridge | Retain admitted executable bridge and logical distinctions | Native correctness replay and separate runtime/maintenance comparison; no executable conversion claim. |
| Sort/head representation | Retain baseline pending measurements | Matched algorithm samples and compile/artifact evidence. |
| Direct selection algorithm | Retain proved selector as serious baseline | Cheap/expensive keys, large integers/input sizes, stack behavior; #808 after acceptance. |
| Full-sort reuse | Retain sorting route | Complete output and retained-query measurements against select-then-sort. |

These are preparation dispositions, not independent-review outcomes. Broader
adoption remains pending every applicable protocol gate and root's reconciliation
with #794. No follow-up issue or shared acceptance has been initiated.
