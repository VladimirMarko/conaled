# What can be specialized before the input arrives?

[#1343](https://github.com/VladimirMarko/conaled/issues/1343) tests
[admissible alternatives and their ranking](compositional-optimization.md)
on two typed programs. The author fixes the transition policy or scalar
expression. A target supplies optional indexed lookup and two limits.
A saved proposal describes how to transform the current source. The
checker rebuilds the residual from that source, so it needs no trust in
an optimizer's code or a cached output. A different source needs a fresh
cost assessment even if the same transformation is sound.

## The replay boundary

[Admission](../../experiments/expressions/staging/AdmitStage.lean)
recognizes ordinary compilation, a run of identical unfolding rules
specified by a depth, or one table construction. The job comes from the
compiler entry point. A pull job accepts depth d up to its static count n.
A row job accepts tabulation only with target lookup. Both check extra
space and expansion allowances before generating the alternative.
Duplication is outside this grammar of legal rewrites. An unsupported
job accepts only ordinary compilation. Inspect `allowed` if rejection
matters. `replay` returns the ordinary trace on refusal.

There are two [residual types](../../experiments/expressions/staging/OpenStage.lean).

* **Pulls.** The [authored change](../../experiments/expressions/typedpull/Independent.lean)
  fixes affine updates, strict stop tests, filters and postprocessing.
  Its two starting pairs and pending slot are supplied to each call.
  The initial values in the example record do not enter the emitted
  transition. The residual holds a typed branch program and a driver.
  Each unfold changes a positive recursive count into one call followed
  by the remaining computation. For n = 6 and d = 2 the driver is
  `next (next (loop 4))`. It references one shared body. A silent step
  still consumes one position. An explicit end leaves the sticky cursor
  absent for remaining positions. The induction in `unfold_eq` executes
  the first call before the suffix and prepends its output if present.
  It preserves the entire final state. Composing with the
  [one-step simulation](../../experiments/expressions/typedpull/Executable.lean)
  and its [finite cut law](../../experiments/expressions/typedpull/Cuts.lean)
  proves `stream_eq` for every source cursor, including a held value.
  The observations are ordered deliveries and saved state at a fixed
  budget. Internal instruction traces and costs can differ.
* **Finite reads.** A typed scalar expression maps naturals to naturals.
  Ordinary compilation leaves a stack program callable at each requested
  index. Specialization runs that program once at each natural from zero
  through seven and returns the vector itself. Dynamic requests have
  type `List (Fin 8)`. The compiler correctness theorem at each input
  followed by vector lookup gives `specialize_eq` for every list, with
  order and repetition. This promise concerns values. It permits changing
  evaluation demand because the scalar language is pure and total.
  For unrestricted natural inputs use the original scalar program
  (`ordinary_eq`). The finite table cannot supply arbitrary indices.

The checker accepts recipes, not arbitrary user-supplied driver trees.
Theorems apply to artifacts built by these constructors. Both residuals
run inside Lean. Driver instructions are interpreted and the underlying
typed bodies use the existing stack evaluator. See
[native sharing](lookup-sharing.md) for the separate evidence needed
at a native boundary.

## Search limits and negative controls

[Search](../../experiments/expressions/staging/StageSearch.lean) uses
[finite ranked search](../../Applications/Optimization/Joint.lean)
over four proposals in order. Try duplication, ordinary execution,
materialization and the largest permitted prefix (zero for other jobs).
Intermediate depths remain replayable. `ranked` proves admission and
minimal quoted price among feasible candidates in the examined prefix.
With fuel f, at most min(f,4) proposals reach the admission filter.
A proposal stores a count without constructing a list of that length.
Quoting uses arithmetic on counts. Only the selected recipe is expanded.
The driver has at most one plus the growth bound nodes. The table
requires eight static slots. Expansion counts one driver node per peel
or one full scalar invocation per table entry. This bounds extra work
in those units. It does not bound the ordinary compiler, the size of a
scalar invocation, numeral bit complexity or dynamic execution time.
Ordinary compilation is required on every target in this experiment.

[Controls](../../experiments/expressions/staging/StageTrials.lean)
distinguish the following outcomes.

* One proposal examined gives unknown and a working ordinary fallback.
  Two find ordinary execution but miss a cheaper table. Four find it.
* Missing lookup, excessive unfolding and duplication fail admission.
  Without expansion allowance the six-step request remains a recursive
  loop. A growth limit of two rejects a saved depth of six. A fresh
  depth of two runs with the remaining four calls recursive.
* After six positions the sample has delivered [(2,0)] and is waiting
  with left value 10. An extra silent pull leaves those deliveries intact
  and moves the right state from (6,4) to (6,7). Observing replies alone
  would miss the error.
* On the [blocked producer](../../experiments/expressions/held/Controls.lean)
  the search for a next yield never terminates. Every bounded residual
  still finishes with no output. This negative example uses the general
  producer driver, independently of the affine example. It separates
  runtime nonproductivity from optimizer timeout.

## Lifetime prices

Charge emitted body size plus one header, then two per extra node or
slot. For pulls, initialization takes the supplied cursor directly.
Charge one terminal check per batch, one per transition invocation and
one per driver call, with an extra dispatch per recursive iteration.
For d unfolded calls that gives 1 + n + d + 2(n−d). `charged` derives
the match from the actual driver structure, allowing other invocation
fees. This abstracts over work inside the shared transition. For rows,
charge eleven per scalar invocation (the example program's instruction
count), including eight invocations at table initialization. Price each
lookup at one on the fast target and twelve on the slow one. The ordinary
program is still compiled for initialization. At emission fee e,
invocation fee c and lookup price l, `table_saves` proves the exact
strict condition for m reads, 8e + 8c + ml < mc.

| Workload | Winner | Build | Initialize | Use | Sum | Direct sum |
|---|---|---:|---:|---:|---:|---:|
| Six pulls per call, twelve calls | Peel six | 544 | 0 | 156 | 700 | 760 |
| Same, one call | Ordinary | 532 | 0 | 19 | 551 | 551 |
| Four batches, 32 reads | Table | 28 | 88 | 32 | 148 | 364 |
| Same, slow lookup | Ordinary | 12 | 0 | 352 | 364 | 364 |
| Single read | Ordinary | 12 | 0 | 11 | 23 | 23 |

The valid table would cost 117 for one fast read. It loses to 23.
Prices exclude proposal selection, shared argument conversion and result
delivery. If each candidate inspection including its quote costs one,
add four for full search and one for replay, or just one for a saved
trace. Direct compilation without planning pays neither. These are
logical tariffs. They imply no native speedup.

## Replay

Run `bash experiments/expressions/staging/replay.sh` in the development
shell. It rebuilds the typed pull prerequisites in temporary directories,
then checks and runs the saved selections **before** building the search
module. The first two lines after the evidence path give the saved
checkpoint and [7,3,7]. The repeated run checks full and partial
unfolding and ordinary code against the source at twelve dynamic cursors,
and cached and ordinary reads against 2i+1 on four rotated lists. It
reports seven deliveries and sum 256. A second cursor and a new index
list exercise the same saved artifacts. The final quotes print build,
initialization, use, sum and ordinary sum. The four staging modules
receive a separate proof audit.
