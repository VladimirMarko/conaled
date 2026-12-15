# Assemble the same stack program without repeatedly copying prefixes

One repeated doubling example has 256 shared bindings. The ordinary
compiler emits 4,353 instructions but revisits 2,230,784 instructions
during append. [`Assembly.emit`](../../../Applications/Stack/Assembly.lean)
produces exactly that program by putting each instruction in front of
an existing suffix.

Use `emit t s` when a client needs the sequence and
`Assembly.realize op t` when it needs the existing certificate interface.
Both are opt-in. The ordinary backend and its definitional behavior
remain available.

## One compiler, three uses of naturality

An arrow from a to b can take a program beginning at b and return a
program beginning at a. Its caller chooses the saved stack and **both**
final indices. Composition passes the suffix to the second builder and
its result to the first. Pairing emits duplication, swaps, pushes and
pops in the ordinary order. The right argument still executes first.

To prove agreement, map each original certified arrow to the function
that appends its code to the given suffix. Associativity proves that
this map preserves composition. A local calculation for pairs checks
the two temporary stack shapes. The existing compiler naturality theorem
then covers every variable, binder and term.
[`map_compile`](../../../SquareKit/FirstOrderProjection.lean) specializes
it to equality between targets with the same objects. Two more uses
project a single instrumented compilation to the ordinary certified
arrow and to its work counts.

`emit_eq` allows the suffix to consume a saved value. The
[`popped` example](../../../Examples/StackAssembly.lean) uses two nested
lets, reaches past both binders, runs a noncommutative operation and
pops a saved number into the final result. With an empty suffix,
`emit_code` gives literal typed program equality. Static dispatch counts
and the measured interpreter therefore transfer for every primitive
meaning and saved tail. The realization stores the same erased model
as the original. `realize_eq` compares the complete logical values.
It makes no claim about allocation.

## Counting work

[AssemblyCost](../../../Applications/Stack/AssemblyCost.lean) counts
cons cases in recursive append. `attach_eq` proves that a counted append
returns the same sequence and visits exactly its left length. A visit
constructs one new logical cons. Nil tests, arrays, machine stack usage,
reference counts and heap allocation are outside this count.

The instrumented target pairs the old block with its size and visits.
Its size is certified for every tail. `Meter.comp_visits` charges the
first block when composing, and `Meter.first_visits` charges the block
running under a push when appending its pop. These are the two append
sites. Second and pair use the same compositions as the original.
`estimate` computes the work alone. It does no list construction and
can be left out of execution.

Write L and R for child lengths. In addition to children's visits a
pair incurs L + 3R + 10. A let binding an expression of length L incurs
4L + 17. The extra append in an application to a pair adds L + R + 7.
The builder has no append sites and never traverses the suffix. It uses
one cons per output instruction. `walk` counts a visit to each term
constructor plus each skipped binder, including the final lookup in
the variable visit. `output_size` gives exactly this number plus six
per pair or let. Both routes traverse both occurrences of a repeated
subtree. A let still compiles its definition once.

| Family | Size | Ordinary append visits |
|---|---:|---:|
| n binary operations extending the left operand | 9n + 1 | 9n² + 14n |
| n shared doublings | 17n + 1 | 34n² + 10n |
| Same after [compact elimination](compact.md) of a discarded point | 17n + 10 | 34n² + 44n + 23 |
| Balanced tree of height n with N = 2ⁿ leaves | 9N − 8 | 27nN − 31N + 31 |

The [family proofs](../../../Examples/StackAssembly.lean) count syntax
occurrences. At equal leaf count the balanced tree requires work of
order N log N for append while a left extension costs order N².
Using a shared let changes the syntax itself. It also changes primitive
dispatches. The suffix builder alone leaves every dispatch in place.

## Replay

Run `bash experiments/expressions/assembly/replay.sh` in the development
shell. The [probe](../../../experiments/expressions/assembly/Bench.lean)
prints the family, parameter, source walk, instructions, ordinary visits
and estimation time in ns. Each route then prints assembly and execution
time in ns. The probe checks output length, value and saved slot. Its
length check uses a tail-recursive traversal after execution. It starts
with a built term and a singleton saved stack.

| Input | Ordinary assembly (µs) | Suffix (µs) | Via realization (µs) | Execution via suffix (µs) |
|---|---:|---:|---:|---:|
| Left 256 | 69563 | 306 | 296 | 402 |
| Shared 256 | 262817 | 705 | 695 | 729 |
| Compact 256 | 263167 | 734 | 697 | 753 |
| Balanced 12 | 174305 | 4602 | 4670 | 6456 |
| Shared 2048 | skipped | 5881 | 5724 | 6031 |

These are individual interpreted samples, with fixed ordering and
runtime sharing. A narrower solution for left extension takes the count
directly and emits a fixed instruction pattern per step. `repeated`
proves the same suffix equation through the general builder. Preparing
the left 256 case took 110 µs by this route. It also avoids needing a
source term. It does not cover the other clients.

At depth 2048 the estimated ordinary visit count was 142,626,816.
The trial omitted that construction. Both fast routes generated 34,817
instructions and executed addition from one, returning 2²⁰⁴⁸ with
42 still saved. Obtaining the estimate alone took 8,775 µs. A caller
that only wants the result has no reason to pay for that estimate.

No instance-specific equality proof is built during these runs. The
realization keeps the old compiler in an erased field. The last probe
counts shared Lean expression objects in each imported type and proof.
One run counted 50 and 3187 for `preserves`, 72 and 143 for `emit_eq`,
75 and 150 for `realize_eq`. Those counts exclude referenced bodies,
auxiliary declarations and the cost of elaboration. Quoting a particular
expanded term or checking a concrete equality by reduction can still
traverse it. The generic proof uses only the local equations. No native
speedup, memory bound or change to the default backend follows from
these measurements.

## Recording a network

The same probe runs both [compressed word](compressed/README.md)
programs at count 16. Its `network` theorem gives equality of the
whole recorded store, result and saved references for any binary
program and saved stack. The final rows print gate count, instruction
count, ordinary append visits, suffix construction time and network
execution time. The times are in ns. These trials start with the binary
term and stop before input binding and index preparation.

| Gates | Instructions | Ordinary visits | Suffix (µs) | Record gates (µs) |
|---:|---:|---:|---:|---:|
| 114 | 1837 | 75866 | 399 | 592 |
| 290 | 5213 | 339498 | 1260 | 1493 |

Assembly can cost about as much as recording the gates in these
samples. It need only be paid once while the same network is retained.
Changing the grouping changes the network. Changing only the builder
leaves it equal.
