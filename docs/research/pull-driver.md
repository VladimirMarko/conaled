# Driving two pull programs across interruptions

For #1341 keep the driver as a small target experiment. An author supplies
the same [two counters and output expression](language-programme/projects/typedpull.md)
as before. The compiler can supply both the loop and its proof. Use a single
cursor **per occurrence** and transfer custody of its pending value on resume.
Keep the direct host loop available. On this interpreter the new code adds
dispatch and buys an explicit, testable control contract.

## What runs

[`lower`](../../experiments/expressions/pulldriver/Driver.lean) links a typed
image's seed and branching stack code into a five-instruction object. INIT
runs the seed. CHECK exits on exhaustion or a dead cursor and otherwise
spends one call. CALL runs one transition, PUBLISH transfers any yield to
the batch, JUMP returns to CHECK. Only a check boundary is resumable.
The host supplies slices, keeps previous output and handles the returned
batch. The instruction interpreter still needs an implementation of recursion.

In [DriverProof](../../experiments/expressions/pulldriver/DriverProof.lean)
the head invariant carries any reversed output prefix through the live
and stopped cases. Four instructions suffice per call, one for the final
check and one more for initialization when starting fresh. Thus `resumed`
and `fresh` rule out interpreter failure for lowered code at the assigned
fuel. They include zero, which initializes on fresh entry and leaves a saved
cursor alone on resume. An end uses a call and returns a dead cursor.
Silence uses a call and keeps the successor, including any held left value.
A dead cursor stays dead. The outer failure option is distinct from this
successful exit. Arbitrary tables have no such guarantee.

`reference` pastes the batch equations by the pull history law. For all typed
pipelines and budget lists, `emitted` then uses initialization and step
simulation to relate both outputs and saved state to the source at the sum
of budgets. For any offer, `selected` compares the chosen representation to
the **original** pipeline through its projection. Resume uses the same image.
No checkpoint compatibility across edits follows. An immutable checkpoint can
be read twice with the same suffix. Abandonment discards it and incurs no
further pulls. Asking again from zero pays for the prefix again.

[Checks](../../experiments/expressions/pulldriver/DriverChecks.lean) instantiate
the laws on the independent change and arbitrary seeds, exercise a held
value, stop, reread and insufficient fuel. `logical` reduces at zero and
agrees for all budgets, yet an ordinary executable caller of this deliberately
noncomputable declaration fails with `lean.dependsOnNoncomputable`.

## Replay and limits

Run `bash experiments/expressions/pulldriver/replay.sh` in the development
environment. It rebuilds #1206, audits five new modules and checks the failed
caller. After installation [trials.py](../../experiments/expressions/pulldriver/trials.py)
generates four fresh naturals (set `PULL_FRESH='15 3 3 9'` to repeat one run).
A new Lean process evaluates [DriverMain](../../experiments/expressions/pulldriver/DriverMain.lean)
against the installed [DriverEntry](../../experiments/expressions/pulldriver/DriverEntry.lean)
object file. Its internal request format is one row per line in
`PULL_REQUESTS`, single spaces, natural fields
`family x y u v p q limit budgets...`. Zero selects the twin counters with
periods p and q and an optional strict right bound (zero disables it,
otherwise subtract one). One selects the changed counters and postprocessing,
ignoring those three parameters. Both use the supplied seed pairs.

Each process listing includes both representations, actual targets, seed
and transition instructions, cumulative outputs and flattened cursors
(empty for dead) at initialization and every cut. See `objects` under the
printed evidence directory. A [Python machine](../../experiments/expressions/pulldriver/machine.py)
follows those targets with its own control, branch and operand stacks,
reusing the [earlier parser and scalar operations](../../experiments/expressions/emitted/check.py).
Redirecting the back edge to itself exhausts fuel. Every checkpoint is
compared with Lean and a [direct recurrence](../../experiments/expressions/typedpull/observe.py)
independent of the listing. A second comparison runs a handwritten host
loop over the same generated subroutines.

The proof ends at the typed interpreter. Lean evaluation of installed
definitions, rendering, parsing, Python, process environment, runtime and
toolchain are trusted for the measurements. This exercises local imports
and a fresh #eval invocation. Neither a native executable nor an arbitrary
installed CLI is certified. #1347 concerns the observable command boundary.

## Execution charges

One instruction per executed stack operation including each chosen IF.
Seed and body are separate. DUP counts occurrences including zero-width
ones. Depth counts saved operands, excluding the active register and branch
continuations. Control counts executed driver instructions, including
the initial zero-budget session and each terminating check. Direct and
stored loops omit this dispatch. Host tests and loop bookkeeping are
unpriced throughout.

Use packed logical cells, one per natural or flag regardless of magnitude.
Products concatenate, unit costs zero. DUP allocates a copy, literals and
scalar results allocate one each. Projections, stack moves and transfers
reuse storage. Peak samples the active value and operand stack at instruction
boundaries (inputs consumed), plus retained output and buffers. A transition
returns three event cells and its cursor. Direct delivery moves two cells on
yield and discards unused cells immediately. A dead cursor releases its
payload. The stored variant moves all events including silence and stop
into a slice buffer, copies retained pairs into a second buffer, releases
the first, copies to output then releases the second. Its two scans visit
one record per call and one per yield respectively. This adds four allocated
cells per yield. The buffers can raise peak even with no yields. Excluded
are control registers, code, input requests, tuple headers, snapshot copies,
printing, and Lean list reversal and append. Repeated cumulative reporting
can itself copy quadratic volume. These prices describe the Python abstract
machine only.

| Run | Seed | Body | Control | DUP | Depth | Output cells | Allocated direct / stored | Peak direct / stored | Stored scans | Cold stack |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Full 32 | 47 | 3296 | 131 | 345 | 4 | 14 | 2565 / 2593 | 42 / 123 | 39 | 3343 |
| Selected 32 | 29 | 2848 | 131 | 311 | 3 | 14 | 1691 / 1719 | 32 / 114 | 39 | 2877 |
| Selected 6,0,1,25 | 29 | 2848 | 134 | 311 | 3 | 14 | 1691 / 1719 | 32 / 96 | 39 | 4662 |
| Selected silent 32 | 29 | 2944 | 131 | 323 | 3 | 0 | 1796 / 1796 | 20 / 113 | 32 | 2973 |
| Selected change 6,0,3,1,99 | 38 | 1228 | 47 | 136 | 5 | 4 | 885 / 893 | 31 / 41 | 12 | 5413 |

Cold stack sums seed and body from scratch at every requested absolute
prefix, including repeats. Direct and generated loops agree on all stack
and storage counters. With periods 2 and 3, six pulls leave both sums at
3 and hold 2. Zero preserves it and one more yields (2,3). The changed
case halts after ten calls. Equal periods 2 still need separate advances.
Two independent traversals of 0,1,2 pair equal elements while aliasing one
iterator yields only (0,1). With effectful reads, eager right demand logs
right then left even when left ends immediately. Left-first logs only left.

For #774 the comparison concerns only finite pure batches. Separate
map/filter controls compare ordered accumulation and sums on empty,
rejected, retained with duplicates, and mixed inputs. The measured event
buffers use the specific release schedule above. A general fold storage
theorem, effect motion and unbounded liveness remain outside this study.
