# Compiling a continuation once or twice

[Issue #973](https://github.com/VladimirMarko/conaled/issues/973)
takes the [scoped Boolean experiments](histories.md) through two
existing categorical compilers. Both return the direct interpreter's
ordered list of successful histories and results for **every** program
and environment. Retain the closure route for deeply nested binds when
the target supports it. The first-order translation works on the stack,
but even one final success can cost exponentially many primitive sites.
[Stack sharing](continuations.md) removes the expansion for a common
result origin. It also exhibits a one-success case that remains exponential.

## The two translations

The ground object is a list of pairs of event words and Boolean
results. A pure slot contains one success, an empty history and its bit.
Both translations compile the [open program](../../../experiments/expressions/histories/compiler/OpenRuns.lean)
with free slots as variables. The environment supplies their values
at invocation. An event contributes a chosen word and returns true.
Failure gives an empty list. Choice appends the two lists. A test
selects between the alternatives using its slot.

* The [first-order route](../../../experiments/expressions/histories/compiler/Specialize.lean)
  lowers a bind to the prefix and **two** copies of its body, one
  specialized at false and one at true. The primitive receives these
  three lists. For each prefix success in order, select the body list
  by its result bit, prefix each later history by the earlier history,
  then concatenate. The control's `split` equation justifies replacing
  a Boolean continuation by these two cases. The stack theorem also
  preserves any tail underneath the input.
* The [closure route](../../../experiments/expressions/histories/compiler/Closures.lean)
  lowers a bind to the prefix and **one** lambda whose newest slot
  receives the result. The bind primitive applies the function to a
  pure singleton for each success. It can call the same closure many
  times. The existing compiler emits categorical code including
  currying, executed with its ordinary function interpretation.

Each primitive and its implementation is visible in `operations`.
The [shared list operations](../../../experiments/expressions/histories/alternatives/Branches.lean)
perform the traversal, copying and concatenation. Neither route
compiles the inside of those operations. Both retain explicit test
alternatives. The proofs give no general lazy evaluation or timing
guarantee.

## Agreement where it matters

[Hiding](../../../experiments/expressions/histories/compiler/Hiding.lean)
uses the graph of filtering out private events as the ground relation
for the [relational compiler](../../../SquareKit/FirstOrderComparison.lean).
The primitive proof includes every related triple of lists, even
those whose first list is empty, contains duplicate successes or
has a history. Here selection always sequences that list.
`stack_hide` transports this agreement to actual bytecode on related
inputs. The source comparison separately uses pure slots.

The [compiled controls](../../../experiments/expressions/histories/compiler/RunControl.lean)
check both results of a free variable, reading through nested binders,
two identical successful alternatives and a visible run after hiding.
Both compilers also exhibit the pruning failure. The prefix offering
false then true has the same first success as one offering only false.
The body fails on false. Only the longer prefix leads to a public
success. Replacing the prefix by its first result is unsound.

## Size of the emitted code

Nest d bindings of a pure false result around a public emission.
No body uses its newest slot. Every source has just one successful
history. Both specialized bodies are identical in this family, so a
[shared continuation](continuations.md) now suffices.

The [size proofs](../../../experiments/expressions/histories/compiler/Expansion.lean)
cover every depth. In the expanded first-order term there are
2^d occurrences of emission, only one of which contributes to the
result. Each step adds a literal and a selection plus two copies of
the previous code. By [calls_compile](../../../Applications/Stack/PrimitiveCalls.lean)
the stack program has 3 × 2^d − 2 primitive calls. In the other
translation there are 2d + 1 primitive sites in the compiled tree
and 7d + 3 total [code cells](../../../SquareKit/ClosurePersistence.lean).

| Binds | Stack calls | Closure sites | Closure cells |
|---:|---:|---:|---:|
| 0 | 1 | 1 | 3 |
| 1 | 4 | 3 | 10 |
| 2 | 10 | 5 | 17 |
| 5 | 94 | 11 | 38 |
| 10 | 3070 | 21 | 73 |

The final replay prints these counts from the artifacts. Each site
counts once per occurrence in the code tree, regardless of internal
sharing in Lean. Site counts exclude list lengths, dynamic closure
invocations, captured environments and allocations. They justify a
choice about code expansion on this family. They cannot predict a
runtime speedup or recover exact source syntax.

## Replay

From the project shell run

```bash
lake build SquareKit.FirstOrderComparison Applications.Stack.PrimitiveCalls SquareKit.ClosurePersistence Compiler
d=experiments/expressions/histories
out=$(mktemp -d)
echo "$out"
cp "$d/alternatives/Branches.lean" "$d/compiler"/*.lean "$out/"
lake env bash -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  cd "$1"
  for m in Branches Specialize Hiding Closures OpenRuns Expansion RunControl; do
    lean -EhasSorry -j1 -o "$m.olean" "$m.lean"
  done
' _ "$out"
```
