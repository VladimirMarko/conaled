# Compiling the next pull

Use `bash experiments/expressions/emitted/replay.sh` in the project shell.
The printed evidence directory contains `rows`, the two initialization
and transition listings per unbounded trial, two more bounded variants
and all checkpoints. The [independent interpreter](../../../../experiments/expressions/emitted/check.py)
executes those listings in Python. It checks the results and counts
against Lean and recomputes the output and residual from input indices.

For the [authored pair of filters](fusion.md) with periods 2 and 3,
the same cuts produce the same nine outputs and a pending 18 after 44
pulls. The next input indices are 19 and 25.

| Typed code | Seed size | Body size | Six pulls | Seven pulls | 44 pulls |
| --- | ---: | ---: | ---: | ---: | ---: |
| Two twin states | 47 | 344 | 619 | 726 | 4,535 |
| Their sums | 29 | 285 | 518 | 605 | 3,800 |

Sizes include both arms of each conditional. Execution charges one unit
per stack instruction or branch reached, excluding the seed from the
three pull columns. Each literal and arithmetic operation costs one
regardless of magnitude. ELSE and END delimit the printed tree. They
incur no charge. Initialization executes each seed instruction once.
Generating the code, reading the source, producing the listings and
running the host driver are separate setup and instrumentation costs.

## What gets compiled

The supported author family uses two independent Twin counters,
reports their sums, selects multiples of p and q, then zips with left
demand. Choosing the periods determines the open sequence expression
`selects p q` and both code recipes. The source connection is proved for
every p and q with the installed update. The recipes are direct
interpretations of this family. Compiling arbitrary Lean functions
supplied to the more general sequence library remains open.

The [ordinary body](../../../../experiments/expressions/emitted/Ordinary.lean)
keeps both components of each counter. It binds the active sum once,
tests it, and advances the chosen pair from (x,y) to (y,x+1).
The [smaller body](../../../../experiments/expressions/emitted/Scalar.lean)
uses the fact that the sum advances by one. It carries the input
indices instead. Both use a flag and a saved value. The two different
states therefore retain six or four naturals including padding. A
valid zero has a set flag. Completion, silence and yield use tags 0,
1 and 2. The compiler emits only those tags from encoded states.
The permissive decoder for larger values has no validation role.

[StreamBlocks](../../../../Applications/Stack/StreamBlocks.lean) gives
two entry points. For a synchronous body and seed it emits executable
code for the same source as ReactiveCompiler. The
[count and sum](../../../../Examples/StreamBlocks.lean) exercise
uses the existing function target. For selected control, each leaf,
binding and guard uses FirstOrder's cartesian compiler via
`StackMachine.compileCode`. The resulting program consumes a typed
register and stack. Retaining the environment adds four instructions
around a compiled expression. A guard additionally needs a Boolean
interpretation of the base value and a target conditional with matching
exits. The executable can use the resulting Flow and a primitive
interpreter without access to a source transition function.
`Block.sound` relates execution to ordinary function evaluation,
including which arm runs, at any stack tail.

The surrounding loop is Lean recursion on the requested number of
pulls. Its counter, accumulator, halt signal and measurements are host
facilities. A single transition has a fixed product result with space
for a label pair and a successor. The reporting loop appends yielded
pairs to an array and builds a list of instruction names for each
active step. The interpreter also uses a typed stack and intermediate
products. These observations give no bound on physical bytes and no
claim about heap allocation or peak storage. The [finite comparison](https://github.com/VladimirMarko/conaled/issues/774)
keeps its own contract.

## Which replacements are safe?

[Substitution](../../../../experiments/expressions/emitted/Replace.lean)
is sequential composition of open descriptions. A port acts as the
identity, replacing ports by themselves uses `bind_leaf`, and
`bind_assoc` gives associativity already on expressions. Their
interpretations inherit those equations. Parallel inputs are independent
and zip selects their steps on demand. The existing operator squares
give compatibility with pointwise replacement of input meanings.
[Compare](../../../../experiments/expressions/emitted/Compare.lean)
specializes this to the two emitted programs in arbitrary pure pipeline
contexts. The reported differences are one application. A map in such
a context still executes through the host interpreter.

[Limits](../../../../experiments/expressions/emitted/Limits.lean)
distinguishes three stronger requirements.

* Duplicating a port gives independent readers. Two references start
  with (0,0). Alternating accesses to one cursor give (0,1).
* Feeding back the next state across a tick gives a unique solution by
  initialized feedback. Output at each tick records availability. A
  separate argument establishes progress. A same-tick Boolean negation
  loop has no solution.
* Executing both candidate branches and discarding the unused result
  preserves every step at every represented cursor. This eager control
  uses two remainder operations per pull. [Selected](../../../../experiments/expressions/emitted/Selected.lean)
  proves exactly one and one increment for the unbounded target.
  Equal results and states alone cannot justify that charge.

## Interruption and completion

The [simulation](../../../../experiments/expressions/emitted/Target.lean)
preserves each tick, so budgets translate one for one. The
[history comparison](../../../../experiments/expressions/emitted/Interrupt.lean)
includes zero budgets, the [measured loop](../../../../experiments/expressions/emitted/Accounting.lean)
and arbitrary cuts. After six pulls, dropping the 2 changes the next
pair from (2,3) to (4,3). Rewinding recovers the same answer and state
at a cost of two pulls instead of one. The next single pull detects it.
For positive p and q the first answer takes two pulls and each further
answer takes p+q. At q = 0 only the initial right zero qualifies.

With the right index limited to 3, the seventh pull discovers the end
while holding 2. [Boundary](../../../../experiments/expressions/emitted/Boundary.lean)
checks that an exhausted right side performs one comparison and no
increment or remainder. This is a separate finite variant of the
scalar machine, compared to the [limited step](held.md). The driver
preserves a halted state across later requests without executing code.

Keep compiler blocks available for explicit conditional control. The
direct author route only supplies the update, observation and chosen
pipeline. Producing typed code still requires an explicit first-order
body and its simulation. The next useful test is to derive the body
from a small typed vocabulary and vary the filter and update without
editing the interpreter. Preserve separate evidence for output, pending
state and work even when the new route matches every tested answer.
