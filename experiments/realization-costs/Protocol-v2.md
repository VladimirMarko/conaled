# Realization cost trial: blocked secondary profile

This prospective amendment preserves Protocol v1 and every original short-run
sample. It replaces the proposed exhaustive secondary Cartesian run, not the
mathematical contracts, decision thresholds or maintenance requirements. No v2
timing has been collected. The incorporated base is
`0801dd2d44cca226a67ffd3d84098dc719f13364`, including accepted #808 at
`f3cb2834c4817410076e10228451dacad35f6452`. Freeze this document and the generated
`design.py` manifest by hash before measurement; bind the executable separately.

## Coverage and selection rule

`design.py` is the exact workload inventory. Selection uses sizes, input structure
and factorial balance, not observed arm rankings. All arms of each block get the
same inputs, batching policy, two warmups and nine recorded repetitions, in fresh
processes with rotating order. Missing repetitions after failure remain visible.

| Block | Workloads | Arms per workload | Cells |
|---|---|---|---:|
| First-order generation | Depths 0,1,8,32,128 | direct, erased, indexed, original compiler | 20 |
| Interval capture | Captures 0,1,7; retained twice-applied functions | direct, erased, indexed | 9 |
| Composition | Depths 0,1,8,32,128 | direct, erased, indexed | 15 |
| Admitted recursive carrier bridge | Captures 0,1,7; same lambda, twice and application, full Boolean tags | old enriched, supplied executable bridge | 6 |
| Selection boundaries | n=0,1; mixed input, expensive key, big integer | direct sort/head, erased sort/head, indexed sort/head, old selector, cached selector | 10 |
| Selection central block | n=256; eight rows described below | same five arms | 40 |
| Selection size/adversity blocks | n=16,4096,65536; four rows per size | same five arms | 60 |
| Full-sort reuse | n=16,256,4096; four rows per size, queries 1,16,256 | sort-once, old-select-then-sort | 24 |
| Key/decoder controls | n=4096, mixed input, all four expense/integer pairs; n=65536 expensive/big | decoder-only and key-only passes | 10 |
| **Total runtime** | **55 blocks** | | **194** |

Central selection block: for each shape `s=0,1,2,3` and expense bit `e=0,1`,
use big-integer bit `b=(s mod 2) xor e`. Thus every shape appears with both
expense levels and both integer levels; each expense/integer pair occurs twice.
This is pairwise balanced, not a full three-factor design.

Size/adversity blocks, identical at each selected size:

| Shape | Key | Integer |
|---|---|---|
| Increasing decoded values | cheap | small |
| Decreasing decoded values | cheap | big |
| All tied | expensive | small |
| Deterministic mixed | expensive | big |

The cheap increasing/decreasing rows preserve score order and expose insertion
sort's contrasting paths. Expensive scoring need not preserve decoded order;
the tied and mixed rows are described by their actual scores, not called sorted.
All five arms remain present at n=65536, including quadratic sort/head.

Reuse uses all four shapes at each size. With size index `i=0,1,2` and shape `s`,
let `v=(s+i) mod 4`; expense is `v // 2`, big is `v mod 2`, and queries are
`[1,16,256,16][v]`. Every size therefore has all four expense/integer pairs and
all three query counts. Each arm constructs the same head-plus-complete-stable-
sorted-output pair, retains it, then consumes its head and entire sequence for
every query. Selection alone cannot satisfy this observation.

Limits: no estimate of all shape×expense×integer interactions; at n=65536 expense
is confounded with shape and integer size is confounded with individual rows.
Reuse does not identify an independent query-count effect for a fixed shape/key
at every size. No interpolation to omitted cells, universal algorithm ranking,
or population-level claim is licensed. The full v1 generator remains available,
but its omitted combinations are unmeasured, not passed. If a decision needs an
omitted interaction, freeze a targeted extension before collecting it.

## Batching and bounded failure policy

The exact initial setup/application counts are in `design.py`. Representation
counts follow the saved post-hibernation plan; bridge starts at 10,000/100,000.
Selection starts with 1,000 applications at n≤16, 10 at n=256 and 1 at larger
sizes. Reuse starts with 10 retained outputs at n=16 and 1 otherwise; queries
are a workload parameter, never a calibration knob. Component passes start at
10. All compared arms use identical counts.

Before recorded repetitions, take three pilot repetitions at each proposed
batch. Increase a phase's common count tenfold, capped at 1,000,000, only when
its fastest arm's median is below 10 ms **and** its slowest arm's median is below
100 ms. If a shared count controls two phases (reuse), both must stay below
100 ms and either may trigger the increase. Stop expansion on any failed arm.
The final common counts are then fixed for all arms. Preserve every pilot;
do not pool pilot and recorded samples. This bounded rule may leave a fast arm
resolution-limited rather than make a slow algorithm dominate calibration.
Selection's single first-use observation is never scaled or ranked as steady
execution. Only its repeated-application phase is calibrated.

Every native process has a 120-second wall timeout and 8-GiB address-space cap.
At the first timeout, OOM or abnormal process exit for an arm/workload, retain
the command, batch, clocks and output; do not launch its remaining pilot,
warmup or recorded repetitions in this campaign. Emit explicit unavailable
records linked to that failure, including unattempted repetitions. Continue all
other arms on the same input and final common counts. Do not substitute a smaller
input or infer a numeric ratio from the timeout. If failure occurred during a
batch expansion, that attempted common batch remains final; no winner-dependent
rollback. A correctness mismatch stops the campaign for repair and invalidates
affected comparisons, rather than being treated as a slow arm.

Root may grant separate windows for representations, central selection, large
selection, reuse and controls. A requested window budget stops between native
processes, reserving the full 120-second timeout; unscheduled work stays pending.
Resume from durable state with identical batch/arm order. No running process is
counted across suspension. Save UTC, monotonic, boottime, process/load context,
exact source/artifact/candidate identity and failure records per window.

Report v1 medians/MAD/min/max and paired descriptive intervals (seed 795,
10,000 resamples). A ranking needs all nine valid paired repetitions and no
failure, contamination or resolution limitation in the relevant phase.
V1's 10%/20% regression and benefit thresholds are unchanged. Calibration's
100-ms ceiling is a work-budget rule, not a relaxed decision threshold.

## Separate evidence streams

* **Allocation:** repeat the representation blocks, selection central/boundary
  blocks, and reuse blocks three times with clocks disabled and fixed starting
  counts. Use `IO.getNumHeartbeats` deltas, documented by the pinned Lean runtime
  as current-thread small allocations. These include benchmark loop/container
  overhead, are neither bytes nor residency, and do not count all GMP/internal
  allocations. Check zero-work versus allocating-loop counter controls first.
  Keep first-use, setup and application counts separate; report raw deltas,
  not subtraction-derived application allocations. Native optimizer evidence
  and generated C explain paths without replacing these observations.
* **Modeled counts:** execute old/cached count observers separately at
  n=0,1,16,256,4096 for all four size/adversity rows. Check actual returned
  records and exact counts against proved laws; singleton old=0 score calls,
  cached=1. These observers are not runtime/allocation measurements.
* **Stack:** three fresh runs per old/cached arm at n=16,4096,65536, cheap/mixed,
  with stack limits 256 KiB, 1 MiB, 8 MiB, `LEAN_MAIN_USE_THREAD=0`, apps=1.
  Record effective limits and failures. Whole-process/input/output stack costs
  prevent attributing an exact byte count to selector continuations. Apply the
  same first-failure skip rule within each stack cell. No global host changes.
* **Compile:** matched per-arm fixtures for stack, interval capture, selection
  packaging and unrolled composition at depths 0,8,32,128. All fixture arms
  share imports, primitives and source/observation contracts. Separate Lean
  elaboration/proof checking without C emission, Lean with C emission, native
  compilation, and native link processes. Two warmups/nine repetitions, RSS
  and C/object/executable sizes; common dependencies are hash-pinned and reused.
  Ordinary Lean without `-c` is not claimed to be kernel-only time. Do not
  subtract phases. Runtime-deferred and source-unrolled composition are distinct
  workloads and must remain separately named. Freeze the exact fixture inventory
  and generated sources before allocating its separate measurement window.
* **Contracts and maintenance:** retain arbitrary-decoder theorems, independent
  exact-output checks, nonidentity decoder controls at offsets 0,10,17,
  reversed-interval controls, arbitrary stack tails, complete logical recovery,
  both tag values, original positive/negative replays and both bounded migrations.
  V1's repair/proof/adapter budgets and root's independent #794 evidence still
  apply. #810's score-closure optimization is outside this trial.

## Scheduling estimate, before samples

Runtime inventory is 2,134 scheduled warmup/recorded processes rather than the
old 7,876, plus retained calibration pilots. Reserve 10–20 minutes for
representations, 10–20 for central/small selection, 15–35 for large selection,
and 10–20 for reuse/components. These are engineering scheduling ranges,
not observed performance. A first failure is capped once per arm/workload:
the four n=65536 rows have 20 arm cells, hence at most 40 minutes of timeout
waiting if all fail; the 12 sort/head cells alone have a 24-minute ceiling.
Successful near-timeout repetitions can exceed these estimates, so use resumable
windows rather than promising a total runtime bound. Other sizes can also fail.
Allocate compile probes separately (initial estimate 15–30 minutes), and
allocation/stack/count controls separately (10–20 minutes, subject to failures).
Native preparation is still pending and is not part of application runtime.
