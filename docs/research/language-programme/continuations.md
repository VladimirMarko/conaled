# Sharing a Boolean continuation on the stack

At depth eight a program can return 256 successful histories and
use just 19 primitive calls on the stack. Another program of the
same depth returns one success but needs 2,298 calls with this
compiler. The difference is what we can prove about a prefix
**before** compiling its body.

## One result origin, any number of successes

For each [open experiment](../../../experiments/expressions/histories/alternatives/Branches.lean),
[predict](../../../experiments/expressions/histories/compiler/Origin.lean)
one of three facts.

* There are no successes.
* Every success returns the same constant or the bit of the same
  input slot. Its value can depend on the environment.
* No prediction. This includes genuine mixtures and failures of the
  analysis to identify a common result.

Choice and branching combine predictions. An empty side contributes
nothing. A bind looks through the new slot to the prediction for the
prefix. The theorem covers every successful occurrence, every
assignment and every interpretation of events as words.

The [new lowering](../../../experiments/expressions/histories/compiler/Reuse.lean)
uses the same first-order categorical compiler, stack instructions
and primitives as [double specialization](lowering.md). For an empty
prefix it emits failure. Given a common origin, the compiler supplies
that slot or constant to the body just once. A let stores the pair of
prefix and body lists. The old selection primitive receives the prefix
and **two references to the same body result**. It still combines each
prefix history with each selected suffix history in order. For an
unresolved prefix the compiler retains both specializations.

The stack theorem preserves the entire ordered answer and every stack
tail. The result covers programs from the open syntax with pure
input slots. An arbitrary list is a legal target value but need
not be a pure slot. [Giving a slot two successes](../../../experiments/expressions/histories/compiler/CompareWork.lean)
makes the original lowering return two and the new one four on a
read followed by a read of the result. There is no optimization
claim for arbitrary target programs. The example that offers false
before true and then fails on false still succeeds.

## Bounds and controls

The [bound](../../../experiments/expressions/histories/compiler/Bound.lean)
charges at most one site per leaf, one extra per choice or bind, and
two extra per test including its input. Only an unresolved bind doubles
the body budget. This is linear in source tree size when every bind
has a prediction. The proof covers arguments costing at most one site,
including variables from the open context. The compiler can recompute
predictions while traversing nested prefixes. The bound measures
emitted sites, excluding compile time.

At depth d, the original pure chain now takes 2d + 1 calls. In the
live family each prefix offers the latest bit twice, and the last test
emits that bit. The new program takes 2d + 3 calls and has 2^d results.
Changing the input changes every output. The [closure program](../../../experiments/expressions/histories/compiler/Invocation.lean)
has the same number of stored primitive sites but makes 5 × 2^d − 2
primitive calls and 2 × 2^d − 2 continuation invocations.

The mixed family offers both bits at every prefix. The new stack
program still takes 5 × 2^d − 4 calls. Worse, the
[inversion family](../../../experiments/expressions/histories/compiler/Inversion.lean)
flips the latest bit at each step. This is deterministic, yet the
analysis joins the two different constants as unknown. Even the
specialized body is analyzed without propagating the known input.
There is one successful history and 9 × 2^d − 6 calls. This is a limit
of the analysis. [#1000](https://github.com/VladimirMarko/conaled/issues/1000)
asks how far compact first-order compilation can go.

## What the counters measure

[Stack instrumentation](../../../experiments/expressions/histories/compiler/Work.lean)
runs the original instructions. Every stored primitive site executes
exactly once. [Closure instrumentation](../../../experiments/expressions/histories/compiler/ClosureWork.lean)
runs the original categorical code with costs attached to ground
values. In this image each slot is a pure singleton with no prior
work. A bind invokes its body once per successful prefix. Costs from
both alternatives count even at a test. This accounting assumes
eager evaluation, without memoizing calls. Reusing a previously
charged value could double count it in arbitrary categorical code.

Counts below are from [running the artifacts](../../../experiments/expressions/histories/compiler/CompareWork.lean)
at depth eight. Each triple gives original stack, shared stack,
then closure. The live and inversion families start with true.

| Family | Successes | Stored sites | Primitive calls | Closure invocations | Pairs built by sequencing and tests |
|---|---:|---|---|---:|---|
| Pure chain | 1 | 766 / 17 / 17 | 766 / 17 / 17 | 8 | 255 / 8 / 8 |
| Live | 256 | 2042 / 19 / 19 | 2042 / 19 / 1278 | 510 | 2304 / 511 / 2304 |
| Mixed | 256 | 1276 / 1276 / 33 | 1276 / 1276 / 1276 | 510 | 2048 / 2048 / 2048 |
| Inversion | 1 | 2298 / 2298 / 35 | 2298 / 2298 / 35 | 8 | 766 / 766 / 17 |

Scans count left-list cells at choice and prefix visits at selection
and bind. The live family uses 1021 / 25 / 1021 scans. The event-copy
counter charges one per left-hand word cell per output pair. All
these prefixes have empty words. A separate control with two nonempty
prefix words copies two event cells on each route. The charges omit
intermediate list allocation, stack shuffles, environment capture,
counter overhead and sharing by the host. They give no wall-time
prediction.

Use the shared stack route for predictable results, especially with
repeated successes. When the result is hard to predict and closures
are available, the closure route can save substantial space. Neither
choice removes the need to represent the requested output.

## Replay

Run `bash experiments/expressions/histories/compiler/reuse.sh` from
the repository root in the development shell. It replays the earlier
comparison first. The new rows print success count, closure sites, the
three work records in table order and agreement of the output lists.
