# Realization cost trial, protocol v1

Issue #795. Frozen before measurements on 2026-12-08. Base:
`cedc0fc729f6b56250d928c937afd247bf05a479`. Run only in the assigned
`opencode/795-20261208` checkout. Root grants the quiet measurement window.
Preparation checks performed during concurrent builds are correctness evidence,
not timing samples. A protocol amendment must precede affected measurements and
retain this version and the reason for the change.

## Workloads and contracts

| Family | Matched arms | Inputs and observations |
|---|---|---|
| First-order generation | `compileRealization`, `IndexedCode.ofTerm`, `compileCode`; original certified compiler as additional baseline | Same typed increment-chain source and `StackMachine.RealizationExamples.Prim`; depths 0, 1, 8, 32, 128. Generate code, retain and execute it. Compare exact instruction listings and output, including a nonempty stack tail. Semantic model uses the existing choice-defined meaning. Original runnable baseline uses the proved equal `execute` meaning. |
| Higher-order relational capture | `RealizationExamples.selected`, `Indexed (model t)`, original `HigherOrder.compile t` | Same `capturedLambda` and `iterateTwice`, same rational interval primitives. Capture `[c,c+1]` for c=0,1,7, apply to `[-1,2]`; compare both endpoints with independent interval arithmetic. Include reversed interval inputs as execution controls without asserting nonvacuous enclosure. |
| Composition | Erased horizontal, staged indexed horizontal, direct function composition | Same interval increment map and same complete model, depths 0,1,8,32,128. Compare both endpoints. Separate composition setup from retained repeated application. |
| Recursive higher-order carriers (#796) | Executable bridge and existing enriched source compiler where admitted | Existing arithmetic bridge, lambda capture, twice, supplied evaluation primitive, case and let. Retain exact Boolean tags, chosen decoder execution and off-image negative claims. Logical `forward`/`backward` are proof checks, never executable adapters. A noncomputable original program is a rejection control, not a timed failure compared with successful execution. |
| Selection algorithm (#791) | Existing sort/head, existing direct selector; #808 cached selector after root acceptance | Complete tagged records; n=0,1,16,256,4096,65536; increasing, decreasing, all-tied, deterministic mixed keys. Cheap keys and expensive pure keys (64 modular recurrence steps); small and big integer keys (2^128 offset). Exact first maximum, including first-on-ties and empty input, checked by independent stable Python selection. |
| Full-sort reuse | Sort once, retain complete sorted output and query head plus consume complete sequence; separately select then sort for the same output pair | n=16,256,4096; same key/data variants. Compare complete stable descending sequence and head. Repeated queries 1,16,256. Selection alone is inadmissible for this observation. |

For selection, the representation-only arm fixes the sort/head algorithm while
varying erased/indexed/direct packaging. Algorithm arms use direct executable
functions and identical keys. Do not attribute algorithm differences to erasure.
Resource-count observers run separately from uninstrumented algorithms.

## Measurement procedure

1. Pin source hashes, candidate SHA, Lean/toolchain and dependency manifests,
   Nix lock, compiler commands/options, CPU model, kernel, available memory and
   process observations. Preserve generated C and executable hashes. Use private
   output directories; dependency artifacts are read-only inputs.
2. Build the harness and dependencies before runtime measurement. Record Lean
   elaboration/proof checking, Lean C emission, native C compilation/linking,
   executable/object/C byte sizes and compile-process peak RSS separately.
   Elaboration-only and emission runs are separate processes, not subtraction
   estimates. Compilation uses `leanc -O2`; no global scheduler or host changes.
3. Obtain a root-authorized quiet window, recording its identifier. Record load
   and process observations before/after each batch. Any overlapping heavy work
   invalidates that batch for ranking; retain it as contaminated evidence.
4. Each runtime cell gets two unreported warmups and nine recorded repetitions,
   rotating arm order deterministically by repetition. Each arm runs in a fresh
   process. Report raw samples, median, min/max and median absolute deviation.
   Paired ratios use the corresponding repetition. A deterministic bootstrap
   (seed 795, 10,000 resamples) gives a descriptive 95% interval for median ratio.
   This small local experiment does not establish population-level performance.
5. Use internal monotonic clocks around application setup/capture and retained
   application separately. Process startup, input generation and printing stay
   outside these intervals. Force results through checksums and retain independent
   correctness runs with full observations. Setup measurements must construct
   runtime-dependent terms/environments, not merely load precomputed constants.
6. Fixed batches: generation/setup 1,000 operations; retained arithmetic
   application 10,000; selection/full-sort 1 per repetition. If a cell is below
   10 ms, mark resolution-limited; an explicitly recorded secondary run may
   multiply batch size by 10 up to 1,000,000, using the same batch for every arm.
   Primary samples remain visible. Per-process limit: 120 seconds, 8 GiB address
   space. Timeout/OOM is a result. Do not shrink only a losing arm's input.
7. Report runtime peak RSS as memory footprint, never allocation. Attempt a
   practical allocator observation only if supported by the pinned runtime/tooling;
   state instrument coverage and overhead. Otherwise allocation bytes/counts
   remain unavailable. Generated `lean_alloc_closure` sites describe code, not
   dynamic allocation counts. Key/decoder work, integer costs and continuation
   space are separate observations or explicitly unavailable.

## Preset decisions and limits

These are trial decision budgets, not facts about expected performance.

* Correctness is mandatory: full observed equality, preserved old contracts,
  generic recovery statements and rejection controls. No tolerated mismatch.
* A representation is eligible for bounded adoption only if every applicable
  primary cell has no unexplained median runtime/setup regression above 10%,
  descriptive ratio upper bound at most 1.20, and compile time/peak RSS/artifact
  size regressions at most 20%. Resolution-limited or contaminated cells cannot
  establish an advantage. Missing measurements prevent a performance-based
  adoption decision for that dimension.
* A speed-benefit claim needs median ratio at most 0.90 and the descriptive upper
  bound below 1.00, independently for setup and retained execution. Do not average
  away a failing family. Algorithm arms get their own recommendations.
* Two migrations only: first-order typed stack generation and relational captured
  interval functions. Preserve old public entrypoints, generic correctness
  hypotheses and exact observed outputs. Use isolated facades; rollback removes
  only this experiment. No production file migration.
* Maintenance budget per migration: at most three new shared adapter declarations,
  two changed client call sites and one additional recurring proof obligation per
  client change. Record actual compile attempts/repairs, transparency settings,
  duplicate implementation/proof declarations, setup work and recurring work.
  Line counts are inventory only, not author-time or maintainability measurements.
  Exercise one primitive change and one source/composition change through both
  old and migrated facades. Preserve failed attempts in external records.
* `accept`: all relevant gates pass and #794's independent compatibility/author
  evidence supports that family. `refine`: a named repair or missing measurement
  prevents adoption. `retain`: the baseline satisfies the contract and a migration
  has no demonstrated benefit within budget. Root reconciles #794's findings;
  this author does not inspect or coach held-out callers.

## Validation and handoff

Prove any new optimization before measuring it. Ordinary adapters should reuse
existing correctness/recovery laws. Audit all safe declarations in the isolated
formal module, including private/generated proof declarations; only `propext`,
`Classical.choice`, `Quot.sound` are allowed. Retain existing #790/#791/#796
positive and discriminating negative checks. Root supplies integrated acceptance
for the exact candidate, while this checkout supplies isolated proof/execution
checks and source/artifact receipts.

Deliver raw commands, inputs, outputs, exclusions, negative results and uncertainty,
plus a per-family accept/refine/retain matrix. #808 incorporation requires root's
accepted revision; its algorithm has already separate ownership. #793/#797 are
not prerequisites for the existing route trial. Native harness build time cannot
be counted as application runtime. Neither full logical recovery from an erased
model nor equality after decoding implies recovery from machine data alone.
