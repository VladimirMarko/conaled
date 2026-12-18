# When does a stored finite function save work?

On the binary identity, the next pivot is always the next diagonal entry.
Finding it by scanning still reads all the preceding zeros. Each read can
repeat earlier elimination steps. The [production solver](../../Applications/Matroid/ColumnReduction.lean)
stores an array of residual entries at every pivot. This experiment (#1324)
compares three ways to implement a residual column and tests the same
decision independently on a periodic stencil.

## What agrees

[PivotScan](../../Applications/Matroid/PivotScan.lean) records each accepted
label and the first nonzero row of its residual. With a pivot column b
and row i, the update on another residual x reads

    x[j] - (x[i] / b[i]) * b[j].

* Composition retains the two functions for x and b.
* Projection builds a vector and returns its lookup function.
* The vector version returns the whole array across the call boundary.
  The production solver and the trace share `vectorExtend`.

`trace_eq` and `vectorTrace_eq` prove agreement without algebraic laws.
Both implementations use the same operations and the same zero test.
Over a field, `trace_linear` identifies the trace with successive compositions
of linear maps. `trace_labels` removes row observations and recovers the exact
ordered basis, and `trace_decision` recovers the production Boolean test.
The existing independence theorem then applies to the set of input labels.
A repeated occurrence need not create a dependency.

The [stencil](../../Applications/Memoization/Stencil.lean) combines the previous
values at j and its neighbour. The neighbour map and binary operation can
be arbitrary. `stored_eq` gives equality at every depth, including at
coincident indices. The [checked controls](../../Examples/FiniteSharing.lean)
relate the vector to the existing function representation, check the binary
arithmetic, and give an effectful refusal. Two reads that each increment
a counter give a different observed pair if the second result is replaced
by the first. The pure proofs give no permission to merge such calls.

## Work before optimization

Count scalar operations, source entry reads, vector constructions and slots
written separately. Charge one read per leaf and one operation per binary
node. `pivot_work` replays the composed update on a list of accepted pivot
rows with these counters in place of coefficients. Before the next column
there are k accepted pivots. One requested residual entry uses four earlier
entries because b itself came through the same k−1 reductions. The counters
give 4^k reads and 4^k − 1 arithmetic operations. Multiply by the number of
rows tested on this column, at most r. Even a zero entry incurs its full
cost in this strict tree model. For a stencil output at depth k,
`stencil_work` gives 2^k reads and 2^k − 1 operations.

For a table schedule count an initial copy and one fresh width-r vector per
stage. `schedule_eq` sums this convention for any fixed per-stage charge.

| Evaluation | Source reads | Arithmetic | Vectors built | Slots written |
|---|---:|---:|---:|---:|
| One column, k retained pivots | r | k(1 + 2r) | k + 1 | r(k + 1) |
| One stencil, k updates | r | kr | k + 1 | r(k + 1) |

Each pivot stage reads the stored pivot and current vector at i once for
the ratio, then both vectors at each j. Add k(2 + 2r) table reads and
one lookup per row tested. The stencil adds 2kr table reads and one per
requested output, plus kr neighbour indices. Sum the column rows of the
table over the scan, counting each pivot's construction on its own column.
With immediate release of dead intermediates the pivot scan needs at most
k retained vectors and two working vectors, and the stencil two working
vectors. The tree schedules allocate no residual vectors. These are counts
of logical table allocations and entries. They exclude closure storage,
lists, inputs, runtime headers, physical allocation reuse and garbage
collection. The assignment of those charges to the code is a manual cost
model. Lean proves the counter equations, not a bound on backend allocation.

At width 1024 and depth six, one stencil result takes 64 source reads and
63 additions by composition. All 1024 results cost 65536 reads and 64512
additions. The table uses 1024 reads and 6144 additions in both cases.
`demand_reversal` checks both inequalities. Paying even for the first
table can lose when only a few entries are needed.

## Timing controls

On dalco (Intel i9-9900K, Lean 4.35.0), each row below reports median
elapsed microseconds. Each pair alternates which policy runs first.
The [field driver](../../experiments/finite-sharing/Field.lean) runs four
pairs. It compares the linear trace with its rows erased against the
production ordered basis over ZMod 2. This includes trace construction
and erasure on the reference side. The
[portable driver](../../experiments/finite-sharing/Main.lean) runs six
pairs and compares the complete traces on both sides. Its Fin 2 operations
use multiplication for division. `binary_trace` and `binary_vectorTrace`
prove agreement with the field reference. The native measurements cover
these small kernels, leaving compilation of the full field library outside
the experiment.

The inputs are prebuilt identity columns and ordered labels, or a 1024-entry
UInt64 row starting at one with cyclic successors and addition. Sparse
requests read index zero. Dense requests read the whole row. Each timed
call checks equality of the complete requested list with a precomputed
expectation, forcing the observations. For the stencil this expectation
comes from the stored implementation, with independent semantic agreement
provided by `stored_eq`. The clocks exclude input preparation, expected
results and printing. Small timings include clock and call overhead.
These are local observations without a statistical performance guarantee.

| Kernel | Rank or depth | Interpreter composed | Interpreter alternative | Native composed | Native alternative |
|---|---:|---:|---:|---:|---:|
| field | 4 | 886 | 92.05 | — | — |
| field | 6 | 21,890 | 231 | — | — |
| field | 8 | 469,109 | 452 | — | — |
| field | 10 | 9,489,694 | 762 | — | — |
| pivot | 4 | 173 | 21.50 | 6.39 | 1.64 |
| projected | 4 | 182 | 5,748 | 6.39 | 331 |
| pivot | 6 | 4,439 | 58.64 | 138 | 4.12 |
| projected | 6 | 4,335 | 6,038,315 | 139 | 290,553 |
| pivot | 8 | 93,189 | 122 | 3,047 | 9.70 |
| pivot | 10 | 1,900,781 | 216 | 61,925 | 15.67 |
| sparse | 1 | 3.48 | 773 | 0.17 | 53.63 |
| dense | 1 | 1,521 | 1,052 | 97.54 | 71.22 |
| sparse | 6 | 55.61 | 3,730 | 3.49 | 247 |
| dense | 6 | 56,384 | 4,042 | 3,412 | 259 |
| sparse | 10 | 911 | 6,129 | 48.74 | 391 |
| dense | 10 | 910,607 | 6,476 | 55,113 | 413 |

The projected variant is a negative control. At rank six it did more work
than ordinary composition. In the generated Main.c the specialized
`PivotScan_extend` function accepts the final row argument, calls
`Array_ofFn` and immediately reads that one index. Each read can therefore
construct the entire table again. In contrast `vectorExtend` takes the
previous vector once and returns a vector. The stencil consumer likewise
binds the full vector before mapping lookup over the requested indices.
Inspect the generated calls after changing compilers. Reusing a closure
does not certify reuse of any result. The [native lookup experiment](lookup-sharing.md)
checks the producer calls across this boundary (#1352).

## What the compiler would have to establish

The [argument selector](language-programme/tariff/README.md) (#1048)
can retain a seed and charge projections. With a function as that seed,
each projection may still be followed by an application. Choosing which
nested uses refer to the same argument (#1102) and sharing weakened sites
by reference (#1120) leave this application cost open.
[Product demand](language-programme/projects/dedup.md) (#1083) unions
requests through lets and retains whole inputs for available primitive
calls. This can describe a fixed product of rows once unpacked. A dynamic
first-nonzero search can stop early and its requests depend on the residual.
Computing and maintaining those requests has its own cost (#1309).
For example, after six stencil steps index zero depends only on initial
indices zero through six. Retaining just that result cannot answer a later
request for index 512. Changing initial entry 512 by one changes the latter
answer by one and leaves the former unchanged. A sparse plan must retain
access to its source or enough additional information to regenerate missing
entries. The fixed-consumer timings above exclude replanning and invalidation.

[Representation](../../Applications/Memoization/Representation.lean)
licenses replacement of total functions through lookup, and
[counted traversal](language-programme/traversal.md) supplies bounded
enumeration. Neither alone derives a caching decision. Here the author
supplies the finite index range, stage boundary, operation, storage
choice and consumer. A policy for #1342 should compare lookup multiplicity
and storage limits, including any demand analysis. The pivot example
reuses results for one input column and retains accepted columns while
processing later ones. Stencil tables can be discarded after the next
stage. Changing the input requires rebuilding the affected residuals or
stencil layers. No incremental reuse across input changes is assumed.
The current drivers measure the two supplied strategies and one failed
encoding. They make no optimality claim about selective memoization.

## Replay

Run in the project development shell from the repository root. The
drivers write comma-separated kernel, size or depth, alternative flag,
zero-based trial and nanoseconds. False selects composition. True selects
the named alternative, projected lookup only on the projected rows.

```bash
lake build Examples.FiniteSharing
lake env lean --run experiments/finite-sharing/Field.lean
lake env lean --run experiments/finite-sharing/Main.lean
out=$(mktemp -d)
lake env lean -c "$out/Main.c" experiments/finite-sharing/Main.lean
leanc -O2 -o "$out/run" .lake/build/ir/Applications/Matroid/PivotScan.c \
  .lake/build/ir/Applications/Memoization/Stencil.c "$out/Main.c"
"$out/run"
```

## Choosing during a scan

The [batch compiler](sharing-policy.md) accepts requests or a bound on
their number. During elimination, discovering even the next request can
require running part of the computation. [AdaptivePivot](../../Applications/Matroid/AdaptivePivot.lean)
uses a different fact about this consumer. Finding the first nonzero
entry at row i certifies that all earlier entries are zero. Retaining
the column then needs only the value just found and the unexamined
suffix. Rejection examines every row. Either way, the final residual
needs exactly r row evaluations under this schedule.

Keep a bank of the d accepted residual vectors and their pivot indices,
newest first. Both policies use that bank. The eager one applies the
production vector update from oldest to newest. The frozen one computes
one multiplier per pivot. To find multiplier j, evaluate its pivot row
using the j earlier multipliers and divide by the stored pivot entry.
Freeze the multiplier and a reference to the pivot vector. Evaluate
each requested final row by folding these updates over its source entry.
If the search fails, discard the list without constructing a new vector.
On success, tabulate using zeros, the saved pivot and the suffix.

`row_eq` identifies each answer with the eager result. `complete_eq`
uses the first-hit property and `attempt_eq` gives the same rejection
or the same row and entire stored vector. Equality of the new banks
matters because all future queries depend on them. `adaptiveTrace_eq`
preserves every accepted label and pivot row for any policy based on
the current depth. The [independence client](../../Examples/AdaptivePivot.lean)
recovers the production Boolean and linear independence on the set of
input labels. It also checks the binary arithmetic used in the driver.

### The decision before seeing the pivot

The [tariff](../../Applications/Matroid/PivotTariff.lean) counts logical
payload slots allocated during this step, scalar operations and tests
for zero. Let h be i+1 on success or r on failure. Let b be r on
success or zero on failure.

| Implementation | Arithmetic | Slots allocated | Zero tests |
|---|---:|---:|---:|
| Composed tree from the earlier model | h(4^d − 1) | 0 vector or multiplier slots | h |
| Eager | d(1 + 2r) | (d+1)r | h |
| Frozen | d² + 2rd | 2d + b | h |

The tree retains closures and may retain their source environments.
It is the separate reference and cannot switch midway using just
its closures. For the two bank policies, dr existing scalar slots
remain live and b more become persistent. Besides that bank, eager
needs at most two live vectors under last-use reclamation. Frozen
needs d multiplier slots, d references and room for the accepted
vector. Each algorithm also has control data, including the row
enumeration of length r, recursion of depth O(d) and O(d) pivot
metadata. The tariff excludes these, input and table reads, index
comparisons, list links and result reporting. Slots model allocation
volume, separate from peak live space and physical heap traffic.

The frozen preparation sum is 1 + 3 + … + (2d−1) = d². The final
pass uses d terms per evaluated row. `square`, `terms`, `evaluations`
and `frozen_arithmetic` check this schedule. The model assumes strict
sharing of the multiplier list. In the generated C inspected for this
run, the frozen branch binds the result of `freeze` before building
the row closure. The costs are source charges, not measurements of
backend instructions.

An author sets the arithmetic fee. Charge one per allocated slot and
zero test. Quote both policies at h = b = r and prefer eager on ties.
`attempt_bound` relates the actual result to either alternative and
bounds the selected price by **both** advance quotes. This comparison
does not assume future answers. With r = 8, d = 3 and fee 4, rejection
would make frozen cheaper by two despite the eager choice. The driver
charges d list visits to get the depth, two quotes and one comparison
for selection. Fixed policies have no planning charge. The model
allows a fixed policy to omit the depth traversal.

### Interpreter and native controls

[Adaptive.lean](../../experiments/finite-sharing/Adaptive.lean) checks
the expected ordered pivots with composition, production vector steps,
both fixed bank policies and the selector. It then replays the charges
on each observed step. Both backends printed identical observations
and charges at fee 4. The selected column below excludes planning.

| Input | Eager | Frozen | Selected | Planning | Zero tests | Final bank entries in scalars |
|---|---:|---:|---:|---:|---:|---:|
| Eight rows, pivots at 0, 7, 1, 2 | 1234 | 1224 | 1224 | 36 | 38 | 32 |
| Change column 3 from 3 to 10 | 1458 | 1510 | 1448 | 39 | 34 | 40 |
| Twelve rows, rejections at depths 2 and 6 | 9325 | 9527 | 9105 | 145 | 213 | 72 |
| 64 rows, repeated first column | 7083 | 5887 | 5887 | 43 | 579 | 128 |
| Four rows, three zero columns | 24 | 12 | 24 | 9 | 12 | 0 |
| No rows, two columns | 0 | 0 | 0 | 6 | 0 | 0 |

The changed column creates an extra pivot at row 3. Planning erases
the advantage over eager on that input. The mixed depths give a win
against both fixed policies even after planning, 9250 versus 9325 and
9527. This narrow margin depends on what the author prices. A compiler
can use a certified first-hit consumer and a proof of completion from
the unexplored suffix. A request cap alone would miss the zero prefix.
The author still supplies a pure producer, the algebraic update,
the bank representation and the tariff. This trial leaves the ordinary
independence solver in place.

The [working vector experiment](#ordered-updates-with-a-working-vector)
saves the ratio before overwriting any row. It charges r slots with
eager arithmetic and weakly dominates both bank policies on success
under this tariff. On rejection frozen can still save the output
allocation. Charging for repeated writes can also change the choice.

Replay from the project shell with

```bash
lake build Examples.AdaptivePivot
src=experiments/finite-sharing/Adaptive.lean
out=$(mktemp -d)
lake env lean --run "$src" >"$out/interpreted"
lake env lean -c "$out/Adaptive.c" "$src"
leanc -O2 -o "$out/run" .lake/build/ir/Applications/Matroid/{PivotScan,AdaptivePivot,PivotTariff}.c "$out/Adaptive.c"
"$out/run" >"$out/native"
diff -u "$out/interpreted" "$out/native"
cat "$out/native"
```

## Ordered updates with a working vector

[Issue #1439](https://github.com/VladimirMarko/conaled/issues/1439)
separates two questions. Can the compiler prove that every read still
returns the intended value? Can the runtime reuse the destination array?
The first is a law of the update. The second also depends on aliases
that may be invisible in a pure specification.

### Permission and fallback

The [ordered sweep](../../Applications/Memoization/OrderedSweep.lean)
visits indices in increasing order. Its `Safe` premise permits arbitrary
changes to entries strictly before the current index. The caller must
show that the next output is still correct if all later entries and the
current one retain their original values. `sweep_eq` then proves vector
equality with fresh tabulation. This permits capturing a small amount
of data before the sweep. Capturing the entire old vector can preserve
correctness while preventing reuse.

* [Pivot reduction](../../Applications/Matroid/PivotSweep.lean) starts
  from a fresh vector per input column. Before each sweep, compute the
  ratio from the current pivot entry and the read-only bank. This one
  saved scalar makes each write depend only on its own destination
  entry and the bank. `fusedStep_eq` preserves the entire updated bank
  or rejection. `fusedTrace_eq` recovers the ordered labels and pivots.
  No pivot prediction or dynamic policy search is needed. The ordinary
  solver remains available.
* [Stencil selection](../../Applications/Memoization/StencilSweep.lean)
  takes a pure neighbour function and a request to retain the input or
  consume it. Retention selects a fresh table and returns the original
  too. Otherwise the planner finds the first edge pointing backward
  and checks all edges. Every backward edge must point to that same
  saved index. `reuse_iff` characterizes this fixed order and one-value
  discipline exactly. Planning takes at most two traversals of r indices
  and one additional neighbour lookup for the saved target. Each sweep
  needs at most one saved payload and its index. If the check fails,
  use a fresh r-entry output. `iterate_eq` proves agreement with the
  stored stencil at every depth, with the plan computed outside the loop.

The [controls](../../Examples/OwnedSweep.lean) include the empty
case and a four-entry cycle. Starting at [1,2,4,8], a naive sweep adds
the new first entry 3 to 8, giving 11 instead of 9. Saving the old
first entry repairs the cycle. The predecessor map has several
different backward targets and the same repair fails. The fallback
can be conservative for a combine operation that ignores a neighbour.

The source-level permission concerns the outputs requested at this
boundary. Lean's pure vector type cannot attest that the caller or
a captured closure has no other live reference. A compiler targeting
destructive writes must additionally prove exclusive ownership or
guard each write. In this Lean toolchain, `lean_array_fset` calls
`lean_array_uset`, which uses `lean_ensure_exclusive_array` in
`$(lean --print-prefix)/include/lean/lean.h`. If the reference count
does not permit reuse, the runtime copies the array. The alias control
deliberately bypasses the retention plan while keeping the old input
live. Both results must remain correct.

### Repricing the mixed depths

Use the same 22 columns, r = 12, arithmetic fee 4 and 213 zero tests
as above. The sum of prior depths is 79. The working vector allocates
22·12 = 264 slots over the run and updates 79·12 = 948 entries after
initialization. Eager allocates and initializes 1212 slots. With the
same arithmetic this saves exactly 948 allocated slots. The two
strategies perform the same number of payload writes. Frozen writes
230 slots including its scalar and reference pairs. All methods retain
six pivot columns, 72 scalars. These prices exclude enumeration lists,
control data, the call stack and saved scalar registers.

Charge w additionally per payload write. [The tariff](../../Applications/Matroid/PivotSweep.lean)
checks the saving against eager for every w and weak dominance over
frozen on acceptance for w = 0. The [driver](../../experiments/finite-sharing/Owned.lean)
uses the observed pivot rows to account for work after execution.
The old selector still uses its original decision and pays 145 planning
units in both rows. The three fixed methods pay zero planning units.

| Write fee | Working vector | Eager | Frozen | Original selector including planning |
|---|---:|---:|---:|---:|
| 0 | 8377 | 9325 | 9527 | 9250 |
| 2 | 10801 | 11749 | 9987 | 11042 |

At fee two frozen wins. The example checks a reversal even on one
successful step. These are logical prices. The trial does not derive
an optimal policy over arbitrary mixtures.

### Backend observations

The [probe](../../experiments/finite-sharing/check_owned.py) runs each
control in a separate process. It compares interpreter, ordinary native
and instrumented native replies. Temporary copies of generated C count
completed array tabulations at the named producers and record each
sweep index, exclusivity before the write and any change of array
address. The hook calls the original set primitive. A copy is observable
as a new destination while the shared original remains live. The probe
does not measure the interpreter's allocations, total heap bytes, list
cells or elapsed time.

* The native working-vector run built 22 residual vectors, the eager
  reference 101 and the original selector 71. All returned the same six
  pivots. All 948 sweep writes were exclusive with unchanged addresses.
* Both the direct stencil and cycle used four exclusive writes.
  Three cycle iterations used one initial table and twelve exclusive
  writes. Requesting the old value or using multiple backward targets
  built one fresh output with no sweep writes. Forcing the aliased
  sweep caused one copy on the first of four writes. The original
  [13,14,15,16] survived.
* A first driver closed over a literal input and used its trace in
  an assertion and in a local pricing loop. Two native initializers
  evaluated the trace separately, producing 1896 writes. The replay
  supplies runtime data to a separate pivot function. [#1455](https://github.com/VladimirMarko/conaled/issues/1455)
  records the initializer question.

Replay from the project shell. The generated symbol checks are specific
to this compiler. Inspect the generated calls if the checks fail.

```bash
lake build Examples.OwnedSweep
lake env python3 -B experiments/finite-sharing/check_owned.py
```
