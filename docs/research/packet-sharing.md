# What can two callers share?

The packet service needs a new phase to restart, and a witness to report.
How much work survives if both consumers use the same classifier? For
[#1481](https://github.com/VladimirMarko/conaled/issues/1481) the strongest
distinction was between **passing a function and passing its result**.
One table implementation even built the whole table for every request.

## First check what can change

The [classifier](../../Examples/PacketClassifier.lean) has eight keys.
Key 2s+b means phase s and input bit b. Each call returns the next phase
and the first witness there. `installed_step` in the
[choice proof](../../Examples/PacketSharing.lean) uses the
[compiled branch law](../../Applications/Stack/GrammarTable.lean) to
relate row lookup to actual typed code and the grammar observation.
For a reachable phase this is precisely the phase and selected witness of
the extended word. We price the row classifier, excluding command planning,
session status and stack dispatch. Each demand is a list of independent
keys, including repetitions. The service still owns sequencing.

Four fresh schedules all implement this same function (`correct`).
A fifth uses a caller-supplied eight-entry table with evidence of equality
to the original installation. The edit changes the preferred annotation
on packet 10. Compare **all** classifier keys under the requested
observation, including the phase. Key 2 changes (false,true) to
(false,false). The exact caller needs a fresh result. The branch caller
can keep the old table because the projection sets the annotation to false.

This yields an executable admission test. `guard_iff` compiles the whole
comparison down to the presence of the table and two flags. Fresh
schedules always qualify. For reuse require the original preference or
the branch observer. A new grammar or mode requires a new proof. An
untrusted cache needs validation of all eight entries or an authenticated
provenance link. We assume the supplied typed cache. A stale physical
table is never reinterpreted as the new exact function just because one
batch missed key 2.

[Finite choice](policy-directed-choice.md) keeps the candidate, including
which data to use. `selected_answer` applies to any supplied prices and
`selected_letter` takes the result back to the word specification.
`modeled` compares the chosen candidate to every admitted catalog member
without samples. A synthetic complete epoch favors a table even for one
key. Change the preference or remove one sample and the entire ranking
falls back to the fixed tariff. The epoch records mode, version, cache
presence, ordered keys and admitted IDs. The protocol and target strings
are trial constants. The caller must change them with the measurement
context. No claim of authentic measurements follows from completeness.

## Count actual calls before applying a tariff

The two consumers in recomputation invoke separate projections. In the
closure version both receive the same function. A bound result gives
both consumers one computed pair. Passing a completed vector to `fetch`
gives each request a lookup. The following numbers count classifier entries
in the instrumented native run, for each preference separately.

| Batch | Recompute | Bind | Share function | Pass vector | Delayed vector |
|---|---:|---:|---:|---:|---:|
| One key 2 | 2 | 1 | 2 | 8 | 8 |
| Sixteen copies of key 2 | 32 | 16 | 32 | 8 | 128 |
| Keys 0 through 7 | 16 | 8 | 16 | 8 | 64 |

The last column is a negative control outside the catalog.
`delayed` maps a partially applied `prepare`. In the generated C the
key is another parameter of that function. Its table branch calls
`store` inside the per-key call. The explicitly passed vector instead
crosses a non-inlined batch boundary once. Both are pure and agree
extensionally. Source occurrences, closures and dynamic entries count
different things. These observations depend on this lowering and the
marked call boundaries. They do not resolve the separate
[closed initializer question](https://github.com/VladimirMarko/conaled/issues/1455).

For the vector built by `ofFn`, the probe checks the entry sequence
and completed array size. Eight results fill eight logical slots. The array is
exclusive at this observation point. It may be aliased later. Read-only
reuse permits aliases, while [an in-place update](finite-sharing.md)
would require its own order and ownership justification.

A sixth run, also outside the catalog, replaces tabulation by a map
over the eight keys. `same_table` proves equality. This lowering exposes
two array writes per key. Instrumenting both generated update sites
records a placeholder before classification and the answer afterward.
The first write sees a shared key array and changes its address. The
remaining 15 see exclusive storage and preserve its address. This
path pays a copy even though the source has no explicit copy operation.
The probe counts calls to the update primitives, excluding internal
copy traffic and allocator work.
Every schedule also emits one pair per key. All reports agree with an
independent eight-case oracle in the interpreter, ordinary native and
instrumented native runs. The temporary link keeps the static installed
literal and the production lookup. It skips the unrelated PacketReplay
initialization graph and collects unused sections. The measured unit
excludes process startup.

Charge three units per call and one per vector entry written or read.
Exclude common reporting, closure construction, comparisons inside a call
and selection itself. For n requests recomputation and shared functions
each cost 6n, binding 3n, fresh storage 32+n and retained storage n.
The first tie at positive crossover goes to binding at n=16 by catalog
order. At 17 cold keys storage wins by two. A single exhaustive pass
costs 24 bound versus 40 stored. Three passes together cost 72 versus 56.
Splitting them across three incompatible exact versions would cost 120
stored. Even one full cache comparison against eight fresh calls costs
at least 24 before reads and equality tests, exceeding the saving of
16 at eight keys. Prefer binding there if evidence is missing.
Selection still scans five entries and building the epoch key traverses
the workload. The tariff gives an optimum inside its catalog only.

## When sharing changes meaning

For the [fair row machine](operational-sampler-substitution.md),
`PacketDraw.marginals` computes the two fresh joint-law sums for either
bit. Both equal the copied diagonal mass of one half. But
`unsafe_copy` separates (false,true), with probability zero for copying
and one quarter for fresh draws. On the checked tape copying stops at
cursor 2 after two transitions. Fresh execution uses cursors 2 and 4.
Restarting the second draw at zero ends at 2 after four transitions.
Equality of individual distributions says nothing about preserving the
joint event or the returned cursor. Even the [pure producer](shared-producer.md)
needs a lag bound to share under fixed storage. Here all queries address
a fixed finite domain.

## What transfers to the decoder?

Use [the same 17 columns](../../Examples/MatroidBlockOrder.lean) and
[observation controls](packet-origins.md). A layer holds a label, a
three-bit column and a feasibility function closing over a reduction
of the remaining columns. [Installation](../../Applications/Matroid/SyndromeDecoder.lean)
prepares 17 layers with 16+15+…+0 = 136 suffix-column visits. Retain
these immutable layers to remove that work from later calls. The retained
functions include elimination data. Seventeen layers is neither a byte
count nor a cap on live syndromes. Rebuild on a changed order, layout
or matrix. A cap change requires rechecking legality. The inputs and
symbol costs enter later, so they can change without another preparation.
Recompute winners, selected assignments and observed prices. A new
observer may invalidate the chosen order even when its score survives.

The [meter](../../Examples/DecoderMeter.lean) separates the two. `retained`
preserves the entire vector on each input. `exact_retained` uses the
permutation hypothesis for optimality. `replayed` checks an execution
receipt by recomputing from the supplied order and input. One pass
records every live width, another runs the instrumented decoder. Candidate
tests equal twice the sum of all widths except the final one by
`charged`. A test includes one symbol-cost evaluation and one suffix
test in this model. Comparison among winners and the cost of each
feasibility function are separate. Replay certifies the recorded
execution. Permutation validity and order optimality require other evidence.

The identity order tests 130 candidates with peak 8 and returns {5,9}
for a received one at 5. Exchanging positions 0 and 5 costs 146 tests
at the same peak, returning the empty support. Each has distance one
and five optimal assignments. With an all-zero input the swapped order
still returns empty but its distance changes to zero. Checking only the
support misses the stale score. The timer checks both, including rejection
of the old receipt on the changed input.

Using the same finite selector, `storage` compares repeated rebuilds
at 136 visits per request with one preparation and a one-time fee for
each of 17 retained layers. `dimensions` derives both numbers for every
permutation. One request ties at zero fee, so rebuilding wins by order.
At sixteen requests retention wins at zero fee if at least seventeen
slots can persist between calls. With only sixteen slots it is inadmissible.
At fee 120 the two tie again. Peak live states during execution remain
a separate constraint. This tariff excludes the common execution,
reporting and optional receipt replay.

The [independent enumeration](../../experiments/packet-sharing/decoder.py)
tests all 131072 assignments. For each cut it counts the distinct prefix
syndromes of complete feasible words. It checks all measured widths,
the candidate count, minimum score, multiplicity and membership of the
reported support. The tie choice comes from the [separate checked
controls](../../Examples/DecoderSelection.lean).

Observed milliseconds on dalco in the Lean interpreter, rounded.
Each row has one preparation, a successful execution replay and a
stale replay on zero. The last three columns are medians of five
batches, always running rebuild before retained. A batch of sixteen
alternates the received one at 5 and zero. Setup is excluded from
retained time. Report scans the returned vectors for nonzero indices.

| Order | Requests | Setup | Replay | Stale | Rebuild | Retained | Report |
|---|---:|---:|---:|---:|---:|---:|---:|
| Identity | 1 | 9.13 | 32.82 | 32.63 | 21.04 | 12.19 | 0.017 |
| Identity | 16 | 8.89 | 32.15 | 32.12 | 332.88 | 193.22 | 0.220 |
| Swap | 1 | 9.22 | 37.04 | 36.49 | 22.68 | 13.91 | 0.018 |
| Swap | 16 | 8.91 | 36.24 | 36.16 | 371.26 | 226.89 | 0.230 |

For one request, retaining with setup is close to rebuilding. At sixteen
the preparation saving is visible even after one replay. Replaying every
request would erase it. These samples include neither interpreter startup
nor order discovery, printing, proof checking or Python enumeration.
Host load and fixed run order limit timing comparisons. The native
packet counts above say nothing about native decoder performance.

Use the existing choice interface to retain admitted candidates and
invalidate incomplete evidence. The shared rule stops there. The packet
has a finite function table. The decoder retains functions that compute
feasibility on demand and an order that can affect ties. A common
materialization policy would hide the most important remaining decision,
which orders preserve the required selection at a given live-state cap.

## Replay

In the development shell from the repository root, run

~~~sh
lake build Examples.PacketSharing Examples.DecoderMeter
lake env python3 experiments/packet-sharing/check.py
lake env python3 experiments/packet-sharing/decoder.py
~~~
