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
