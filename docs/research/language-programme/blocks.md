# One stored continuation per Boolean binder

At depth eight, [inverting the latest bit](continuations.md) eight
times returns one history. The earlier stack compiler specialized
the unknown body twice at every bind and stored 2,298 primitive
sites. The [new lowering](../../../experiments/expressions/histories/blocks/LowerBlocks.lean)
uses 249 sites including structural operations, and executes 112
instructions. It needs a target extension. The earlier technique
remains available on the unextended stack.

## What changed in the target

The [block language](../../../experiments/expressions/histories/blocks/Blocks.lean)
keeps typed straight-line stack programs and adds sequencing of
blocks, a test consuming a bit and a loop containing a typed body.
The test follows the structured branch in the [packet experiment](feeds.md).
The loop calls the same stored body on an environment extended by
one pure bit. The body runs with an empty operand stack and returns
with an empty stack. The caller retains its own stack. A nested
loop can only call a proper subprogram. There is no operation for
manufacturing a function or calling a value loaded from a slot.

The ground object is still a list of successful event words with
Boolean results. An open input stores n bits as n nested pairs with
singleton lists, each with an empty word. The caller supplies this
environment once. Extension adds one pair and one singleton using the
earlier environment. Reading an old name walks through the more recent
pairs. The load and retaining load expand through the existing
first-order compiler. The branch test inspects only a pure slot.
Its fallback on an empty list has no source interpretation here.
The theorem covers the supplied pure operations, with any fixed
mapping of event labels to words. It does not justify effectful
operation implementations or arbitrary computations for input slots.

The loop's [two strategies](../../../experiments/expressions/histories/blocks/Loop.lean)
both traverse the original prefix in order. For each success, prepend
its history to each of the corresponding body's successes. Retain all
duplicates. Repeated execution enters the body once per success.
Reuse first scans to see which bits occur. Execute the body once for
each present bit and use its list for all matching entries. Neither
strategy enters a body for an empty prefix. Reuse lasts just for the
current loop invocation and its environment.

`correct` proves agreement with the original experiment for either
strategy, every environment of the specified form and every stack
tail. [The clients](../../../experiments/expressions/histories/blocks/Compact.lean)
also compare against the earlier stack and hiding semantics. In
`select`, the first bit chooses a read of the other slot or itself.
After a further emission the program reads back the chosen result
under the new binder. No choice of origin is required at compile time.

## Storage

Let N count source constructors and n count initial variables. For
the [projected code](../../../experiments/expressions/histories/blocks/Stored.lean)
a reference to slot i, starting at zero, costs i+1 projections.
The bound is 21N plus the sum of the indices at reads and tests,
hence at most 21N + N(n + N). With [one address operand](../../../experiments/expressions/histories/blocks/Packed.lean)
per load the bound is **21N**. This counts a load opcode and its
operand as two sites. It counts every block constructor and program
cell, including terminators and sequencing, counting an instruction
with its list cell. Types, proof terms, serialization and the bit
width of a natural address are outside this measure.

The compiler can emit either layout. Expanding the compact form gives
exactly the projected program. Both use the same number of dynamic
steps, including projections. For depth d the expanded sizes are
39d + 17 for live duplication, 29d + 17 for inversion and 41d + 4
for the mixed family. The old exponential example refutes a size
bound for that translation. It leaves open whether another compiler
can achieve polynomial size for this language with just the old
primitives and straight-line instructions.

## Execution

[The order theorem](../../../experiments/expressions/histories/blocks/ReuseOrder.lean)
compares the compiled programs recursively. [The local inequality](../../../experiments/expressions/histories/blocks/Demand.lean)
charges the body at most once for each present bit. Neither executed
steps nor body entries increase with reuse. This says nothing about
memory or elapsed time.

[One run of the counters](../../../experiments/expressions/histories/blocks/Samples.lean)
gave the following pairs, repeated / reused. The first three families
use depth eight and one initial false bit.

| Program | Results | Steps | Body entries | Scans | Joined pairs |
|---|---:|---:|---:|---:|---:|
| Live duplication | 256 | 5873 / 128 | 510 / 8 | 765 / 40 | 2048 / 510 |
| Inversion | 1 | 112 / 112 | 8 / 8 | 8 / 16 | 8 / 8 |
| Mixed | 256 | 4847 / 4847 | 510 / 510 | 765 / 1275 | 2048 / 2048 |
| Empty prefix | 0 | 7 / 7 | 0 / 0 | 0 / 0 | 0 / 0 |
| Interleaved bits | 3 | 58 / 50 | 4 / 3 | 6 / 10 | 4 / 4 |
| Reject after mixed | 0 | 5364 / 4854 | 766 / 511 | 1021 / 1787 | 2048 / 2048 |

Steps count executed straight instructions, tests and loop dispatches.
The entry column counts extensions for body calls. Scans count left
append cells, prefix visits and the additional presence scan for reuse.
Joined pairs count results built by sequencing. The counters also track
primitive calls and event cells copied from the left word. Both
strategies copy two such cells in the interleaved example. Charging
excludes instrumentation itself, including length measurements, and
runtime overhead of list traversal and stack representation.

The live example must produce 2^d successes. In the last row, however,
the final body rejects every prefix result. Exponential intermediate
work remains even with an empty final answer. Choosing whether to
construct the prefix is a separate compiler problem.
[The pruning experiment](pruning.md) removes all that work on rejection
and isolates a harder case with correlated tests.

## Replay

In the project shell run

```bash
bash experiments/expressions/histories/blocks/replay.sh
```

This runs the earlier comparison and checks the new modules in its
temporary directory. The last seven measurements show live,
inverted, mixed, empty, two-slot selection, interleaving and final
rejection. Each prints the expanded size, result count and both bills.
