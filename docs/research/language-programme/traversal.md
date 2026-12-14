# Compiling the loops around a crossing

[Issue #929](https://github.com/VladimirMarko/conaled/issues/929) moves
enumeration out of the [host weaving implementation](families.md).
The new target receives a fixed number of counted loops and straight-line
stack blocks. At input 0 the sample returns an empty array. At input 3
the same program computes three widths and visits six crossings.

```text
collect height
  collect row + 1
    emit parity(body(input, row, column))
```

The [weaving adapter](../../../experiments/held-out-language/Traversal.lean)
uses the original author's expressions. The two substitutions at input 1
exhibit why computing the extent in the right environment matters.

| Substituted input | Row lengths | Row 2, column 1 | Primitive dispatches |
| --- | --- | ---: | ---: |
| 2x + 1 | 1, 2, 3 | 0 | 45 |
| 2(x + 1) | 1, 2, 3, 4 | 1 | 93 |

## Which operations are needed?

* [List folds](../../../SquareKit/ListFoldCompiler.lean) compile a seed
  and a step on a supplied list. Here the input is a number. Supplying
  lists of all row and column indices from outside would leave the original
  enumeration problem with the caller.
* [Ranked loops](../../../Applications/Resources/MeasuredLoop.lean)
  allow a data-dependent stop test, a proof of decrease and an explicit
  state. Here every extent is known on entry to its loop. The first-order
  value types of those programs have fixed product shape. Growing arrays
  would need a representation or a new result operation.
* [Finite iteration](../../../SquareKit/Iteration.lean) includes
  repetition at a given count. The target needs the current index as
  well. Lean's `Nat.fold` already supplies it in increasing order, without
  building a list of indices. Pair it with array push.

A [plan](../../../SquareKit/FirstOrderTraversal.lean) contains one open
expression per bound and one at the leaf. Each bound introduces one natural
variable for the rest. Every level can mention all outer indices. The
leaf type and depth are static. Substitution lifts once at each loop.
Identity and composition hold on the syntax, and evaluating substituted
syntax agrees with pulling back the environment.

The [stack target](../../../Applications/Stack/Traversal.lean) maps the
original categorical compiler over that shape. `build` accepts no input
value. Its blocks are actual typed instruction sequences, each run with
an empty stack tail. Loop nodes carry a bound block and a subplan.
There is no stored user callback, source term or index table in this
control structure. As usual, the chosen primitive vocabulary must itself
have a finite representation to obtain finite code. The examples use
named operations with natural literals.

Lean implements the interpreter, including counters, environment pairing,
primitive meanings, addition for the meter and dynamic arrays. The function
passed to the fold is the interpreter of the subplan at the extended
environment. This is a structured target extending the old stack machine.
It does not add a branch to the original instruction set or produce a
standalone executable.

## Evidence

`dispatch_eq` forgets the meter to obtain the original interpreter.
`batch_values` identifies the counted fold with tabulating the same entries
in order, using the last-element law for array push. With correctness of
the open compiler those two facts suffice for `correct` at arbitrary
depth. `reindex` compares values, allowing costs to change. For two bounds,
`lookup` returns exactly the source cell at legal indices and fails at
every other pair. `storage` counts outer slots and occupied inner slots.

* `same` compares all rows with [the earlier tagged table](../../../experiments/held-out-language/Families.lean)
  for every legal input and every presentation of the crossing number.
  The order theorem compares both sequential substitutions with running
  the original program at the corresponding input for every x. The old
  repair location is also tested with two separate bodies that distinguish
  a row lookup from a column lookup. The display conversion `present`
  is used only to compare output formats.
* [Guarded choices](../../../Examples/ChoiceTraversal.lean) use the first
  index to determine the second bound and return a pair containing the
  size of a fiber and an element. `inspect` characterizes successful lookup
  by the original admission predicate and both values. `admitted` compares
  with the earlier section and `finite` proves the returned bound. Another
  case preserves an empty inner row before a nonempty one.

## Cost of moving control

Count one primitive dispatch for each primitive instruction. This differs
from [unit instruction cost](../../../Applications/Stack/Measured.lean).
For height h let T be h(h+1)/2. Let H and C count the primitive instructions
in the compiled height and crossing, including parity in C.

| Logical work or storage | Host table | Counted target |
| --- | ---: | ---: |
| Height evaluations | 1 | 1 |
| Rows and width computations | h | h |
| Crossings evaluated and stored | T | T |
| Explicit outer row tags | h | 0 |
| Stack primitive dispatches | H + TC | H + TC + 2h |

The host column follows from one `count` at the height and one
`crossingAt` per slot in [the two tabulations](../../../Applications/Memoization/Slots.lean).
[Dependent tabulation](../../../Applications/Memoization/Dependent.lean)
pairs each row with its key. `hostPrice` models those block calls, without
instrumenting Lean's evaluation of the host. The target's `price_eq`
derives its count from measured execution. Both compute the width once
per row. On the target a literal and an addition are now stack primitives.
Loop control, pushes, capacity, physical allocation, host arithmetic and
subsequent reading have no charge in this tariff.

The original sample takes 38 nodes and instructions together, independent
of input height. Its primitive charge is 3T + 2h. `no_fixed_schedule`
rules out matching that charge with one fixed straight-line program,
already at heights zero and one. It does not rule out compressed results,
encodings as numbers or changing the primitive operations.

Keep counted collection as a library compilation option for finite nests
of open expressions. [Optional sampling](sampling.md) tests when a prefix
of each row suffices and measures the extra cost per read.
Unrestricted recursion and arbitrary semantic functions remain outside
this interface.

## Replay

In the project shell, run the original controls before loading the two
comparison modules in their temporary environment.

```sh
set -e
lake build SquareKit.FirstOrderDisplay SquareKit.FirstOrder Mathlib.Logic.Function.Basic
lake build SquareKit.FirstOrderFamily Applications.Memoization.Dependent Applications.Memoization.Slots
lake build Examples.ChoiceTraversal
src=experiments/held-out-language
log=$(mktemp)
lake env bash "$src/replay.sh" > "$log" || { cat "$log" >&2; exit 1; }
cat "$log"
out=$(awk 'NR==1{print $NF}' "$log")
cp "$src/Families.lean" "$src/Traversal.lean" "$out/"
lake env bash -c 'cd "$1" && export LEAN_PATH="$PWD:$LEAN_PATH" &&
  lean -EhasSorry -o Families.olean Families.lean &&
  lean -EhasSorry Traversal.lean' _ "$out"
```
