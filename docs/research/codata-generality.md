# How far does the codata compiler generalize?

[Programme #1449](https://github.com/VladimirMarko/conaled/issues/1449)
tested a pull stream, a parser whose selected proof matters and a producer
that can suspend inside another producer. Adopt the finite service law
for total command protocols and the command driver for bounded batches.
Keep the choice of states, witness encoding and progress arguments explicit.
The compiler derives execution once those choices have been made.

## What an author gets

A local state map suffices when a command on the encoded state produces
the same reply and the encoded successor. Applying that square repeatedly
preserves **all replies and the remaining state**. Given a typed block,
the [driver](../../Applications/Stack/CommandDriver.lean) emits stack code,
generates control for each finite request and lifts a local proof through
execution. [Finite service](../../SquareKit/FiniteService.lean) needs only
total steps for that induction. Equality of unrestricted reply behaviour
uses a further uniqueness theorem. Here the final object is a function from
finite histories and a next command to a reply, in Lean types.

[Checked comparisons](../../Examples/CodataComparison.lean) apply the same
driver theorem to the independently developed row scheduler. One dummy
input clocks one step. Optional state represents halt. Separate events
record halt, silence and yield. Every cut retains the active row. This
uses exactly the same control and proof as the clock and parser. The
row transition itself still uses the function target, since its cursor
contains an arbitrary list suffix. The stack block's finite products of
natural registers have no direct list field. Encoding lists would need a
new representation and proof.

## Three diagrams

Read the arrows as functions on the indicated domain. Equality between
paths concerns the named observations. An observer of the implementation
may ask for more, but then needs a new comparison.

### Filtered pair

```text
counter pair ── filter and pair ──► reference machine
     │ decode                             │ decode
     ▼                                    ▼
two ideals ── filter and zip ──────► sequence ideal

request and reference cursor ── run ──► replies and successor
     │ pack                                     │ pack successor
     ▼                                          ▼
request and registers ── compiled driver ─► replies and registers
```

The [sequence square](language-programme/projects/fusion.md) forgets
finite silent work. The [command square](../../Examples/CommandClock.lean)
keeps every budget, the two natural counters and an optional pending
sample encoded as a flag and payload. It applies to every reference cursor
and both periods, with a closed bit for request handling. Zero budget
cannot consume the sample. Positive periods provide a separate
[delivery bound](language-programme/projects/held.md). A zero divisor
can prevent further hits. The same sequence can cost extra pulls on
reread. [Sum reduction](language-programme/projects/typedpull.md) uses
a separate factorization theorem. [Transport modulo six](stream-settings.md)
preserves the two gates but loses a deadline at six.

### Witness parser

```text
request and valid cursor ── derive ──► decision and residual
     │ forget derivative                      │ forget derivative
     ▼                                        ▼
request and consumed word ── replay ──► decision and new word
     │ classify                               │ encode and classify
     ▼                                        ▼
request and registers ── compiled driver ─► reply and registers
```

[Derivative execution](parser-session.md) covers every native binary
parser and every cursor satisfying the all-suffix invariant. The top square
includes unused letters. A negative decision may turn positive after more
input. A depth-bounded snapshot supplies that decision only in its range.
One derivative call per consumed letter says little about witness cost.

The [lower path](compiled-commands.md) covers tagged atoms and the
independently chosen union of an atom and a two-atom concatenation.
For any starting word, fixed runtime tag and closed bit, the caller can track the
consumed word from requests and returned suffixes. At this index the
encoding is injective, including the unique split of the long witness.
The four-phase machine can lose its tag for the branch observer. Changing
the tag fools that observer while changing the witness. Restoring the
witness without the tag fails. The caller still supplies the classifier,
block, decoding argument and local proof. The second session selected
the change and the original implementer carried it out. The trial tests
library stability and supplies no independent measure of author time.

### Nested producer

```text
outer and inner machines ── install scheduler ──► initial cursor (s, none)
          │ decode at s and each inner seed               │ decode scheduled pulls
          ▼                                               ▼
outer ideal and row meanings ── map then concatenate ──► sequence ideal
```

The [scheduler proof](nested-producers.md) covers arbitrary total steps,
including silent and stopping ones. The first square starts with no active
row. At a suspended cursor (s, some t), s is already the outer successor.
[The residual law](../../Applications/Progress/Nested.lean) appends the
meaning of the outer continuation to the remaining inner meaning at t.
Finite completed rows on a finite completed outer input specialize to
list flatMap. An infinite first row hides later rows, and endlessly many
empty rows never complete.

For the [typed repetition fragment](../../Examples/Nested.lean), fix the
length and value terms and any list of budgets. The second square compares
runs at those same cuts.

```text
reference cursor ── session of NestedRows.rows ──► values and optional cursor
       │ NestedRows.encode                              │ id × Option.map encode
       ▼                                                ▼
target control ──── session of NestedRows.emit ──► values and optional control
```

`NestedRows.simulation` checks one step on every reference cursor.
An inactive cursor encodes as fetch. A live row encodes as wait or send
with the outer suffix, count and value. `Simulates.session_eq` lifts
that square to ordered outputs and the encoded residual, leaving a halted
cursor absent. From a fresh list, `NestedRows.sessions` also identifies
the result with execution at the sum of the budgets. Completion takes
three control pulls per row plus its length and one final check overall.
Adding a wait preserves the ideal while changing a short run.

## What stronger claims cost

| Client | Whole behaviour and progress | Implementation and storage |
|---|---|---|
| Paired stream | Command uniqueness and positive-period progress are separate. | Stack transition and finite command control. The [dynamic driver](pull-driver.md) measures logical cells under its own release policy. Native residency is unknown. |
| Parser | Total finite requests and whole command equality. No promise of eventual acceptance. | Full derivatives may retain history. Compiled examples use two natural registers or one under projection. Command expansion and event storage grow with the request. |
| Rows | Equality of ideals, exact termination for finite repetitions, no universal productivity. | Function lowering and shared command control. No general state compression or storage bound for arbitrary nested machines. |

[Simultaneous recursion](simultaneous.md) illustrates why a fixed-point
equation is insufficient. The clock sends (x,y) to (y,x+1). The stack
execution of that body agrees at every tick with eliminating the second
guarded stream first. The countdown instead uses leastness. Compiling
the size parameter and eliminating the relay recover the simultaneous
selected certificate, including bottom at disabled coordinates. The
ordered solver itself remains mathematical. An instantaneous swap has
many fixed diagonals and a successful one can disagree with the least.
Neither feedback contract follows merely from being a command service.

[Finite pure fusion](finite-producer-fusion.md) preserves the ordered
consumer. Increment and retain even values from [1,3,1,2,5]. Both digit
folds give 2426 in fourteen scalar calls. Keeping both buffers until
filtering ends allocates nine cells and peaks at fifteen including input
and accumulator. Direct delivery allocates no buffer and peaks at six.
Zero-or-one rows have the same value law. Pausing an inner row can keep
its count and payload alive. An output list held before summing also
costs storage. Neither follows the immediate release schedule. A shared
counter read by the predicate can invalidate value fusion itself.

## Decision for the language

Keep coinduction conditional on the selected setting and observation
vocabulary as in the [clock study](clock-observations.md). Sharing an
immutable checkpoint permits distinct futures. Sharing a consuming
iterator changes the requests. Neither authorizes moving effects.
Do not infer arbitrary final coalgebras, automatic scheduler transport,
native allocation bounds or a general grammar compiler.

The strongest common result is the step-to-history proof. The common
lowering applies to finite protocols with explicit transition code.
Similar spelling of stream equations and parser rules supplies much
weaker evidence. Keep these constructions in the library. Defer new
syntax until another author can repeat the translation with fewer manual
classifier and witness obligations. [#1425](https://github.com/VladimirMarko/conaled/issues/1425)
owns the author trials, [#109](https://github.com/VladimirMarko/conaled/issues/109)
the wider recursion laws and [#235](https://github.com/VladimirMarko/conaled/issues/235)
the remaining transport comparisons.
