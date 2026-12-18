# Why reading the last entry can dominate a search

The [trellis search](../../experiments/trellis-order/Conflict.lean) reads
the same columns at many different cuts. Use an indexed array for this
input. In the [original reproducer](https://github.com/VladimirMarko/conaled/issues/1405),
100 interpreted reads of entry 16 of a 17-element `![...]` took 1.19 s
on replay on dalco. The array took 41 µs. At entry zero they took 112 and
49 µs respectively. Both returned the expected checksums, including 500
at entry 16. [`columns_eq`](../../Examples/TupleCases.lean) checks every
position independently of these timings.

## Where the work comes from

At mathlib revision `56a00585`, the literal nests `Matrix.vecCons`
(Mathlib/Data/Fin/VecNotation.lean), which uses `Fin.cons`
(Mathlib/Data/Fin/Tuple/Basic.lean). The latter uses `Fin.cases`.
The example's `cons_eq` checks that step by definitional equality.
In Lean 4.35.0, Init/Data/Fin/Lemmas.lean defines `Fin.cases` by
`Fin.induction` with a successor that ignores the induction result.
The helper `go` passes the recursively computed predecessor result
as an argument. With eager argument evaluation, selecting index 2
calls the tail at 0 and then at 1, even for a tail that simply reads
stored data. Only the second value survives. A direct match on the
index or a zero test followed by `Fin.pred` calls the tail once at 1.

Nesting multiplies this effect. Count one entry to the current selector.
At index zero that is all. At index `i` the induction route adds one
subtree for every index below `i` in the tail. Advancing one position
retains all previous visits and adds a subtree of the same size.
The direct routes add only the subtree at the immediately preceding
index when one exists. [`visits_eq`](../../Applications/Memoization/TupleCases.lean)
proves the resulting counts `2^i` and `i+1` in this model.
`chain_get` gives the same observation for all three routes, including
use as input to arbitrary [stencil iterations](../../Examples/TupleCases.lean).

## Execution checks

From the development shell run
`python3 experiments/finite-sharing/check_cases.py`. The
[driver](../../experiments/finite-sharing/TupleProbe.lean) takes a seed,
index and repetition count at runtime. It reads `seed + index` from
a 17-entry input. The [replay](../../experiments/finite-sharing/check_cases.py)
checks sums and complete ordered event sequences. It uses `lean --run`
and separately compiled C with `leanc -O2 -fno-lto`. Both use the core
selector underlying the notation. The literal above was timed separately
in the interpreter with `lake env lean --run` on the issue reproducer.

* `chain` recursively supplies a tail from a list. Its generated C creates
  a tail closure inside a lookup. The next three modes instead package
  all 17 selectors before reading. `build_eq` checks the untraced
  representation. With tracing, even zero reads build the chain once.
  Repeated reads repeat the visits without repeating the builds.
* `cases`, `match` and `pred` differ in branch selection. At position 16
  the traced readers entered 65,536, 17 and 17 selectors respectively
  in both backends. The interpreter trace covers these prebuilt readers.
  A second native link instruments the generated selector entry directly
  with source tracing disabled. It checks the same orders and also
  observes 65,536 calls for `chain`.
* `split` uses one induction selector with a stored vector tail. At 16
  the source trace records loads 1 through 16. `array` reads just 16.
  Both use immutable vector indexing with no vector update or slice.
  The excess calls already occur without copying a suffix or rebuilding
  the chain. These events measure neither allocated bytes nor reference
  count traffic.

One run on dalco gave these approximate microseconds for 100 reads,
seed 11, with both forms of tracing off. The timer covers the read loop
and checksum. Absolute times include harness overhead and vary with load.

| Execution | Index | chain | cases | match | pred | split | array |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Interpreter | 0 | 92 | 104 | 103 | 118 | 67 | 88 |
| Interpreter | 8 | 8,816 | 13,967 | 643 | 699 | 548 | 85 |
| Interpreter | 16 | 2,195,363 | 3,534,094 | 1,157 | 1,319 | 1,078 | 87 |
| Native | 0 | 5 | 4 | 3 | 3 | 2 | 3 |
| Native | 8 | 1,269 | 939 | 19 | 20 | 25 | 2 |
| Native | 16 | 286,305 | 233,154 | 34 | 35 | 44 | 2 |

The proof concerns an explicit recurrence. Optimizers can change execution
and instrumentation can change optimization. The replay rejects a changed
hook signature or trace so that the diagnosis can be revisited.
For a single nondependent head/tail choice a direct match suffices.
For repeated reads store the data directly when available. Tabulating an
already nested tuple still pays for the initial reads. The evidence supports
this local choice in the trellis search. A general change to dependent
elimination or compiler evaluation would need separate compatibility and
performance evidence.

## Retained slots

A slot stores its tail as data, yet the original [read and write](../../Examples/SlotVisits.lean)
passed a recursive operation on that tail to `Fin.cases`. At index 6
a cold call reported seven reads and seven writes. The interpreter
entered each operation 64 times. The hit on the returned cache entered
read another 64 times. The reported charge tracked the surviving path.

[Slots](../../Applications/Memoization/Slots.lean) now uses the direct
selector from the tuple experiment. Its zero and successor equations
hold by reduction, preserving the sum lookup proof. The example's
`storage_eq` includes representation lookup, complete written states,
values and charges. The `charges` theorem connects those charges to the
direct recurrence. These theorems concern Lean values and an explicit
model. The backend comparison is experimental.

Build `Examples.SlotVisits` and run
`lake env python3 -B experiments/finite-sharing/check_slots.py` from
the project root in the development shell. The [client](../../experiments/finite-sharing/SlotProbe.lean)
uses the actual `Storage.call` twice with different bodies. The second
call must return the first result from the retained state. The
[replay](../../experiments/finite-sharing/check_slots.py) checks both
results, all four cost components and each ordered sequence of read,
write and read entries. For Lean 4.35.0 on dalco the interpreter and
native traces agreed on these counts **per operation**.

| Index | Induction entries | Direct entries | Charge in both |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 1 |
| 1 | 2 | 2 | 2 |
| 2 | 4 | 3 | 3 |
| 6 | 64 | 7 | 7 |
| 10 | 1,024 | 11 | 11 |
| 16 | 65,536 | 17 | 17 |

The interpreter trace inserts `dbgTrace` at the nonempty slot equations.
The native trace hooks the four entry points in generated C, before
compiling with `leanc -O2 -fno-lto`. Both use temporary combined sources
and check outputs again without tracing. For the small native link on
Linux, section collection drops unused code and the temporary cache
object skips initialization of representation, workload and tactic
imports. The harness uses `Slots.setup` and the storage operations
directly. It does not exercise arbitrary clients of those imports.
The measurements count slot entries only. They give no bound on
allocation, arithmetic, elapsed time or other dependent eliminators.
