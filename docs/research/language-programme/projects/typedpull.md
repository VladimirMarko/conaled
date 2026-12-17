# Compiling a pair of filtered iterations

For [#1206](https://github.com/VladimirMarko/conaled/issues/1206),
use the author library for variations on the [Twin comparison](emitted.md).
Keep ordinary emission available. The smaller state saves work here, yet
its generic lowering costs more than the direct scalar recipe. The evidence
supports a reusable experiment for this family. It gives no basis for
building a fixed interpretation of iteration into the language.

## What an author supplies

[Offer](../../../../experiments/expressions/typedpull/Offer.lean)
has two independent counters and a first-order function on the delivered
pair. Each counter has two naturals for a seed and two rows for its next
state. A row (a,b,c) computes ax+by+c on the old state. Observe x+y
before updating. A false continuation guard ends the source. Otherwise
evaluate the rejection test, advance once and yield the observation only
on zero. A zero divisor in the multiples helper leaves the observation
as its own remainder.

[Loops](../../../../experiments/expressions/typedpull/Loops.lean)
also accepts other private products, reads and updates without requiring
an optimization. The iteration, filter, left-first pairing and postmap
are explicit. Each occurrence gets independent storage, including two
uses of one description. The only effects are advancing the demanded
source and changing the saved slot. The arithmetic is pure and total.
Host code supplies a budget and iterates the compiled body. This interface
accepts neither arbitrary host functions nor an instruction to run an
unbounded search inside one pull.

## From transition to sequence

1. A source step uses the old register values. Its meaning is the ideal
   of finite observations. Filter, left-demand zip and map operate on
   those ideals independently of emission. `Pipeline.sequence` uses the
   three earlier squares. An endless silent source need never deliver
   anything. A stop contains positive information about completion.
2. [Splice](../../../../experiments/expressions/typedpull/Splice.lean)
   uses first-order substitution. [Dispatch](../../../../experiments/expressions/typedpull/Dispatch.lean)
   and [Lower](../../../../experiments/expressions/typedpull/Lower.lean)
   bind one observation and compile selected branches. The flag chooses
   the side. A left yield saves its payload, including zero. Only a right
   yield evaluates the postmap. The output tags are 0 for stop, 1 for
   silence and 2 for delivery. Correctness compares the decoded step on
   encoded states. A larger tag also decodes as delivery. Arbitrary
   external states and raw tags would require separate validation.
3. [Executable](../../../../experiments/expressions/typedpull/Executable.lean)
   connects both seed and body via the previous categorical compiler.
   [Cuts](../../../../experiments/expressions/typedpull/Cuts.lean)
   lifts step simulation to optional cursors on **both** sides. After a
   halt, extra budget has no effect. Before that, even the pull that
   discovers termination costs work. The ideal semantics precedes this
   replay convention. Treating a halted cursor as a forever silent source
   would lose the difference between end and starvation. The history law
   applies at every prefix of a cut list.

## When one natural suffices

[Reduction](../../../../experiments/expressions/typedpull/Reduction.lean)
asks for a new typed loop, a state projection, seed agreement and exact
step simulation. The two sides choose independently. Composition keeps
the pending flag and value. `small_sequence` and `small_replay` relate the
resulting code to the original meaning and cursor. Once halted there
are no observable registers.

[Affine](../../../../experiments/expressions/typedpull/Affine.lean)
constructs that evidence for sum observations. Add the two x coefficients
and the two y coefficients. If equal to a common d, the next sum is
d times the old sum plus the two biases. All tests factor through this
observation. If unequal, (1,0) and (0,1) disprove the existence of any
update on sums alone valid for all states. This is exact for factoring
the update. An early halt, a reachable-state restriction or another
projection may permit further savings. The selector retains both
components on refusal.

The choice costs two coefficient additions and an equality test per
occurrence before constructing the selected syntax. Seed folding and
row construction are extra. Scaling by n emits n copies of its input
and n−1 additions for positive n. Large coefficients can be expensive.
Substitution can duplicate an argument, including the supplied pair in
a postmap. Neither compilation nor large-natural arithmetic is charged
by the runtime instruction counts below.

## Replay

Run `bash experiments/expressions/typedpull/replay.sh` from the root.
This includes the direct implementations and their controls. The new
[driver](../../../../experiments/expressions/typedpull/Measure.lean)
prints every instruction and executes at most 44 pulls. The
[second interpreter and oracle](../../../../experiments/expressions/typedpull/observe.py)
reuse the previous Python instruction semantics and independently update
the source registers. Compare each seed and full returned value, including
private registers before projecting the ordinary result. Compare the
Lean branch route against the oracle, instruction charge against the second
interpreter and each remainder count. The first failing step carries
the corresponding raw values on a state mismatch.

Each cell gives seed instructions / static body size / executed body
instructions. Execution pays one per reached instruction including branch
selection. Charge initialization once separately. The last column gives
active pulls / pairs returned, including the first terminating pull when
present. A halted request executes no further code.

| Case | Ordinary | Selected | Pulls / pairs |
| --- | --- | --- | --- |
| Direct 2,3 | 47/344/4535 | 29/285/3800 | 44/9 |
| Generated 2,3 | 47/344/4535 | 29/290/3919 | 44/9 |
| Right below 3 | 47/389/728 | 29/335/643 | 7/1 |
| Right below 4 | 47/389/1062 | 29/335/935 | 10/2 |
| Changed left, postmap | 47/393/5250 | 38/366/5194 | 44/2 |
| Two uses of 2 | 47/344/4583 | 29/290/3967 | 44/11 |
| Independent change | 47/531/1318 | 38/502/1228 | 10/2 |

Both ordinary 2,3 listings match the direct ones in this run. The generic
smaller version still binds an observation even when it is just a register.
It takes 119 more instructions than direct scalar code, including 28 extra
DUP instructions (424 versus 396). The ordinary machine retains six natural
slots, including flag and padding. Either or both reductions save a slot
each. No measurement of native allocation, setup time or peak storage is
implied.

[ControlsPull](../../../../experiments/expressions/typedpull/ControlsPull.lean)
recovers the installed program's transition at every private cursor for
2,3 and transfers the pending 2 after six pulls. Dropping it changes the
next pair. Rewinding needs one extra pull. A right limit of 3 ends on the
next pull where 4 permits delivery. The eager control executes both arms
on the same old environment before selection. It preserves the selected
value but charges two remainders instead of one, excluding dispatch in
that comparison. Two uses of period 2 have separate slots. Replacing
them by alternating draws would make the second selected value 2 instead
of 0 in the first pair. The changed left uses (y+1,2x+1), refused by
the sum test. Its consumer returns the sum and the second value.

## Author comparison

Count UTF-8 bytes including line endings. The baseline definition and
helpers in Offer lines 24–30, 34 and 39–40 take 419 bytes for fixed
periods and a right limit parameter. The direct [ordinary](../../../../experiments/expressions/emitted/Ordinary.lean)
definitions in lines 9–42 take 1,522 bytes and support arbitrary periods
without a limit. The [scalar](../../../../experiments/expressions/emitted/Scalar.lean)
definitions in lines 25–59 take 1,250 including shared helpers, parameterize
both periods and allow a right limit. These slices exclude imports, driver
and proofs. Supplying periods to twin still requires a choice per input.
The new comparison depends on prior infrastructure, including the direct
experiment. The thirteen new Lean modules total 22,993 bytes including
tests and driver. Direct arithmetic remains easier to tune. The main
advantage here is changing either state without writing a new scheduler,
layout or global simulation proof.

A second session set the [change](../../../../experiments/expressions/typedpull/Independent.lean)
after the public programs, emitter and measurement harness were frozen.
The same agent who developed the library applied the edit in the
repository with Lean 4.35.0, with access to the earlier proofs, source,
measurement tools and diagnostics. The setter supplied the updates,
expected outputs and a request to check a cut while holding a left
value. This tests a new request on a frozen implementation. The author
already knew the abstractions. No separate trial budget was set.
Actual model settings, total attempts at the proof, time and token use
are unavailable. After the trial, both Python checks gained failure
messages showing the actual and expected cells together. The comparison
and frozen Lean implementation are unchanged.

Start at (1,0) and (0,1). Advance by (x+y+1,x+2) and (y+2,x+1).
Keep multiples of 5 and 4 strictly below 19 and 40 respectively. Return
the sum modulo 7 and the less-than bit. The 398-byte file worked on
the first build. The [additional check](../../../../experiments/expressions/typedpull/IndependentCheck.lean)
needed proof repairs to specialize the history law, including reducing
local definitions and using sums of cuts. No library repairs were needed.
The public oracle assumed only one remainder per live step. The new
[oracle](../../../../experiments/expressions/typedpull/change.py) separately
counts the consumer remainder and comparison. Both runs deliver (2,0)
and (5,1). Pull 5 yields 10 and advances the left registers to (11,8).
At the six-pull cut, 10 is pending and the stored left sum is already
19. The right search continues through pull 9, delivering the second
pair. Pull 10 tests the left bound and stops before another right read.
Only the right state shrinks. The law covers arbitrary
seeds and cuts. The numerical expectations use the specified seeds.
