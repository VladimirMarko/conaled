# Did the lookup keep the table?

[Finite sharing](finite-sharing.md) found a projected pivot rebuilding a
table. For [#1352](https://github.com/VladimirMarko/conaled/issues/1352)
we can test the consumption boundary without a timer. On Captiva with
Lean 4.35.0, looking up row 5 three times through a function called the
row producer **24 times**. Passing a vector to the consumer took eight
calls. Both printed `[38, 38, 38]` at seed 13.

## What the test promises

For one native process, one seed and one request list, ask whether the
producer is called once for each of rows 0 through 7, in order, with
no more calls during that process. Include empty demand. This deliberately
tests eager production. A direct reader with exactly the eight ordered
requests can also pass that one trace. Neither the existence of a vector
allocation nor the instant at which a row is produced follows from this
observation. Per-process evidence expires when the producer, caller, build
or input changes.

The [producer](../../experiments/finite-sharing/Producer.lean) computes
seed + i² on naturals. [`FiniteProbe.same`](../../experiments/finite-sharing/Lookup.lean)
proves lookup agreement for every seed and valid index. In the
[consumer](../../experiments/finite-sharing/Consume.lean), `mapped`
transfers this pointwise equality through the generic and specialized
readers for arbitrary request lists. The proofs say nothing about the
number of calls. Under a source model that builds a table once at its
`let` and charges one unit per lookup, both of these plans would cost
8 + m for m reads.

```lean
-- Helper returns a function. The consumer maps it over xs.
let t := Vector.ofFn (produce seed)
t.get

-- Consumer binds the table before mapping.
let t := Vector.ofFn (produce seed)
xs.map t.get
```

The first plan passes that source estimate even when its native producer
trace alone already exceeds the whole estimate. The experiment measures
producer calls only. It assumes neither unit native lookup time nor a
cost-preserving Lean compiler.

## Replay

From the repository development shell run
`python3 experiments/finite-sharing/check_lookup.py`.
The [driver](../../experiments/finite-sharing/check_lookup.py) builds
three standalone modules in a fresh directory, using the repository
toolchain and proof audit with the experiment import and inventory.
It compiles each emitted C unit separately with `leanc -O2 -fno-lto`.
Two links share exactly the same lookup and consumer objects. One uses
the original producer object. The other uses the same generated source
with a row event on stderr at entry to the worker
`l_FiniteProbe_produce` (the index is a small Lean natural).
The event is added **after** Lean optimization. The producer lives
across a C translation unit boundary in both links.

For each route the six columns count producer entries on no requests,
one request for 7, three for 5, [0,7,3,7], ascending rows and twice
through descending rows. Seeds 13 and 2⁷⁰ give the same counts.
Each link must exit successfully and print exactly the independently
calculated ordered list and newline. The plain link must have empty
stderr. The traced link must reproduce every row event, including order.

| Source choice under map | Empty | Single | Repeat | Mixed | Dense | Twice |
|---|---:|---:|---:|---:|---:|---:|
| Direct row computation | 0 | 1 | 3 | 4 | 8 | 16 |
| Return vector or bind vector in consumer | 8 | 8 | 8 | 8 | 8 | 8 |
| Return closure capturing vector inside pair | 8 | 8 | 8 | 8 | 8 | 8 |
| Project function, with or without explicit let | 0 | 8 | 24 | 32 | 64 | 128 |
| Local projection, explicit eta expansion or inlined projection | 0 | 8 | 24 | 32 | 64 | 128 |
| Return closure capturing seed inside pair | 0 | 8 | 24 | 32 | 64 | 128 |
| Pass projected function to generic or specialized consumer | 0 | 8 | 24 | 32 | 64 | 128 |

These are twelve individual routes. Inspection of this compiler's
generated C explains why the contrasts are useful.

* **Arity and eta expansion.** Both `projected` and `expanded` take the
  final index before calling `Array_ofFn`. Even `promised` with its
  explicit binding has the index argument and constructs inside the call.
* **Separate compilation.** Moving the non-inlined projection from
  Lookup into Consume as `localProjection` leaves the per-read behavior
  intact. The non-inlined vector helper in Lookup returns a built array.
* **Inlining.** The consumer calls the non-inlined projected worker.
  The inline variant has the array builder in a map loop, with no
  reference to the inline helper left in the consumer.
* **Specialization.** The generic route passes a closure containing the
  seed to `generic`. A specialized worker accepts the seed directly.
  Neither move puts a completed table outside repeated reads.
* **Closure conversion.** With the same pair result type, `captured`
  installs the computed array into a closure slot. `deferred` installs
  the seed and builds inside the lambda. The pair alone guarantees nothing.

## Decision for the compiler

Offer an explicit materialized result when a downstream stage requires
repeated access. Check consumption as well as production. Sparse demand
can favor direct reads. An opaque final backend with just a value contract
gets **unknown** for this resource property. The checker distinguishes a
missing trace from a measured empty trace. It aborts on missing or
ambiguous producer definitions or changed specialization and inlining
markers. Inspect new generated code before accepting a changed toolchain.

This is a regression check on a particular generated interface. It trusts
the compiler, the observed worker boundary and the trace hook. An
unrecognized clone or a producer moved into another unit could escape
that hook. Only the instrumented link supplies invocation evidence.
Like the [command boundary study](https://github.com/VladimirMarko/conaled/issues/1347),
we must check what the actual caller observes. Here the additional
observation is internal work. The two links agree on command outputs for
the trials, with no general proof about installed providers, parsing or
native cost. The [storage choice](https://github.com/VladimirMarko/conaled/issues/1342)
still needs a demand model and a price for maintaining the stored result.
