# When can a compiler store just two columns?

[Issue #923](https://github.com/VladimirMarko/conaled/issues/923)
compares two implementations of the same [weaving draft](held-out.md).
Store every crossing by default. With a proof that the crossing repeats
after two columns, keep only columns 0 and 1 where they exist. At width
one store a single value. At height zero store no rows.

For the original sample, building the shorter representation takes fewer
primitive calls exactly at heights **four and above**. At height four
the counts are 33 versus 38. One successful read from the shorter row
takes one extra remainder. If a read operation and a primitive dispatch
each cost a unit, five reads at the repair location consume the entire
saving. `threshold` checks this last comparison. No machine timing or
universal choice of tariff follows.

## Evidence for admitting a representation

The [materializer](../../../Applications/Stack/PeriodicRows.lean)
takes executable terms for the height, width and crossing. For the
triangular contract the width must compute i+1 at row i. The optional
`Sampler` supplies a positive period p, a primitive computing the minimum
of the width and p, and one proof about the actual crossing expression.
At every environment and every legal i,j, evaluating at i,j mod p must
give exactly the value at i,j. The proof asks for all rows, independently
of the current height. Values can have any first-order type.

The stored result has an optional period and a nested array. Its public
reader first checks the **original** column range. Otherwise a nonexistent
column could appear valid after reduction. It then probes the outer row
and, if present, the inner entry. `read_eq` covers malformed indices as
well as legal cells on materialized stores. `expand_eq` reconstructs the
whole array with a present value at every legal position. `fallback`
equates the two reconstructions. `periodic_subst` lifts an arbitrary
substitution under both indices, and `expand_subst` compares the whole
expanded result at the new input with the original at the pulled input.

There is no proof search here. A caller passes a certificate or omits it.
The library compiles either the original width or its clipped expression
with [the same two loops](traversal.md). In particular a missing proof
costs no dynamic test of the crossing language. The theorems concern the
stores produced by this compiler. They do not admit an arbitrary array
as valid input from an external source.

## Testing an author's changes

The [weaving instance](../../../experiments/held-out-language/Sampling.lean)
embeds the old count expressions into an extensible vocabulary. A caller
supplies tags and meanings for new unary operations. This experiment uses
ordinary Lean definitions and a fixed first-order interpreter interface.
It was conducted after the independent author trial. It measures no fresh
author productivity.

* `parity` reuses the earlier Boolean interpretation to prove the law
  for all old bodies. `complete` and `after_change` compare the entire
  expanded output, in either mode, with the original traversal, including
  after an admissible display map. An option wraps each cell because the
  public decoder can report absence.
* [Two new operations](../../../experiments/held-out-language/NewCrossing.lean)
  test the evidence boundary. Squaring the count and adding one flips
  the crossing parity. A proof that this operation respects equality
  modulo two suffices for `admit` on every old expression. `changed_eq`
  checks the new whole draft. `twice_changed` transports that certificate
  under substitution of twice the input, retaining both local indices.
  The repair flips under the two orders of
  substitution. Separate row and column tests catch exchanging the binders.
* Highlighting exactly count 2 breaks the law on the column variable.
  For periods one and two, column 2 aliases an earlier unmarked column.
  For a larger period p, column 2+p aliases the marked column 2.
  `no_sampler` shows the only possible optional certificate is absence.
  `ordinary_eq` and `fallback_read` check the full implementation.
  At row 2, columns 0 and 2 correctly return 0 and 1. On the row variable
  the same operation admits sampling by reduction.

Thus it is worth distinguishing an operation law sufficient for an
entire grammar from evidence about one use. A future compiler could
combine dependency analysis with primitive laws, emit ordinary proofs
and decline the optimization when neither argument succeeds. These
results require no special syntax for hints.
The [inference experiment](sampler-inference.md) now checks this strategy,
including a valid optimization missed by a three-way analysis.

## What is counted?

For height h, write T = h(h+1)/2. Write S = 0 at zero height and
S = 2h−1 otherwise. Let H and C be the primitive counts of the original
height and crossing terms, including final parity in C.

| Quantity | Full | Sampled |
| --- | ---: | ---: |
| Outer row slots | h | h |
| Crossing evaluations and occupied inner slots | T | S |
| Width primitive calls per row | 2 | 3 |
| Total stack primitive calls | H + 2h + TC | H + 3h + SC |
| Operations per legal read | 3 | 4 |

`stored` and `samples_succ` use the lengths of the materialized arrays.
The measured loop runs one crossing per inner slot. The array index gives
the row, eliminating the explicit h row keys of the earlier tagged table.
Both stores carry one layout field, absent or a positive period. Counts
omit array headers, spare capacity, code size and physical allocation.
The decoder charges one unit per check, probe or remainder. An out-of-range
column costs one and a missing row after the column check costs two.
Expansion performs all the reads and also allocates the reconstructed
arrays. The primitive comparison excludes that separate operation.

`measured` compares the interpreter's dispatch count with the source
expressions. [calls_compile](../../../Applications/Stack/PrimitiveCalls.lean)
connects [bodyCost](../../../Applications/Resources/FoldCompiler.lean)
at unit primitive charge to actual stack code over any tail. This avoided
a Lean conversion timeout expanding the compiler on the extended terms.
No checker resource increase was needed.

## Replay

Use the project shell. The original positive and negative controls run
before the later comparisons. The isolated modules use the same temporary
author environment.

```sh
set -e
lake build SquareKit.FirstOrderDisplay SquareKit.FirstOrder Mathlib.Logic.Function.Basic
lake build SquareKit.FirstOrderFamily Applications.Memoization.Dependent Applications.Memoization.Slots
lake build Applications.Stack.PeriodicRows Applications.Stack.PrimitiveCalls
src=experiments/held-out-language
log=$(mktemp)
lake env bash "$src/replay.sh" > "$log" || { cat "$log" >&2; exit 1; }
cat "$log"
out=$(awk 'NR==1{print $NF}' "$log")
for mod in Families Traversal Sampling NewCrossing; do
  cp "$src/$mod.lean" "$out/"
  lake env bash -c 'cd "$1" && LEAN_PATH="$PWD:$LEAN_PATH" lean -EhasSorry -o "$2.olean" "$2.lean"' _ "$out" "$mod" || exit 1
done
```
