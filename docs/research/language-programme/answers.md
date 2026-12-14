# When is it safe to forget the branches?

[Issue #979](https://github.com/VladimirMarko/conaled/issues/979)
recovers the exact assumptions behind two changes of representation.
Start with the [uniform experiments](readback.md) that respect related
answers and histories. Change both event handlers, the observer and
the starting history freely.

| Observation retained | Exact condition for recovering answers |
|---|---|
| Tree with dead branches, forks and success leaves | Uniformity suffices even without equations on the answer algebra. |
| Ordered list of successful histories and bits, for every observer | Failure is a two-sided identity for choice and choice is associative. |
| Ordered list for a fixed effective observer | Those laws hold on all values obtained by evaluating finite trees with that observer. |
| Number of successes for a fixed effective observer | The preceding restricted laws hold and every successful leaf gives the same answer. |
| Number of successes for every observer | The answer carrier is a subsingleton. |

An effective observer first replays a leaf's history from the chosen
initial word with the two updates, then calls the observer on the bit
and resulting state. A fixed effective observer may have a much smaller
range. Values reachable by a whole tree include zero and results of
combining other answers, in addition to individual leaf values.

## Ordered successes

[ListAnswer](../../../experiments/expressions/histories/ListAnswer.lean)
proves `factors_iff` for individual observers. Offering failure on either
side of a tree preserves the successful list. So does regrouping three
trees. Agreement on all such pairs forces both identity laws and
associativity on the reachable answers. For sufficiency, rebuild any
list by offering the first success alongside the rest, ending at
failure. Evaluating a concatenation then amounts to combining the two
answers. This proves that rebuilding preserves the original result.
No assumption about swapping or deleting successes enters the proof.

Quantifying over observers forces the laws everywhere. Choose the
answers on three distinct leaves freely, using two different bits at
the empty word and one bit at a nonempty word. These three values can
test any instance of associativity. Both identity tests need only one
leaf.

[FamilyAnswer](../../../experiments/expressions/histories/FamilyAnswer.lean)
proves `transfers_iff` for the actual functions. The authored ordered
fold produces precisely the successes of the observed tree. Every
finite tree is available as a uniform family. Conversely, recovering
the family from its tree reduces an arbitrary run to evaluation with
the effective observer. To test necessity, choose append updates
from empty, which leave every observed history intact.

For the [authored demo](../../../experiments/expressions/histories/extension.forms),
`demo_built` supplies a common construction for all answer algebras.
`demo_replay` identifies the rebuilt evaluation with the direct
authored function for every pair of updates, observer, initial word
and final accumulator at the ordered instance. Pointwise generation
alone still does not imply uniformity across answer algebras.

## Counts and sharing

[CountAnswer](../../../experiments/expressions/histories/CountAnswer.lean)
proves `count_iff`. Single successes all have length one. Equality by
length forces their answers to coincide. Together with the restricted
laws this suffices, since the list fold now combines a fixed answer
as many times as the length specifies. If all observers must allow
this, two distinct bits can test any two answers for equality.

For natural addition, zero and a contribution of one per success,
the result is the number of leaves that succeed. The repeated bind
that ignores its bit is the [earlier cost example](readback.md#cost-of-listing-outcomes)
at the ordered instance, by `ignore_ordered`. The same family has an
observed tree with two equal subtrees at each successive depth.
`ignore_count` identifies its answer for arbitrary updates and initial
history with a recurrence that computes one subanswer and doubles it.
At depth ten this gives 1024 by ten doublings. This is a count of
arithmetic steps for that recurrence. It excludes bit complexity and
does not construct the list. The argument relies on equal subproblems.
It gives no permission to remove repetitions from an ordered result.

## Independent failures

[AnswerControls](../../../experiments/expressions/histories/AnswerControls.lean)
checks each missing law separately.

* Left projection on Booleans with false as zero is associative and
  has a right identity. Adding a dead left branch to a true success
  changes the answer. Right projection gives the dual failure.
  The constantly false observer cannot see the first defect because
  every reachable answer is false.
* On naturals make zero neutral on both sides and combine positive
  inputs by `x + 2*y`. The two groupings of three ones give 5 and 7
  with exactly the same successful list.
* The ordered fold detects swapping distinct bits. Counting detects
  a removed duplicate. Even a lawful additive target can distinguish
  singleton lists of different bits or histories given a different
  observer.

## Replay

Run from the repository root in Bash with the development environment
active. This uses the same reader and preserves the earlier checks.

```bash
set -eu
lake build Examples.ExpressionLibrary
d=experiments/expressions/histories
out=$(mktemp -d)
cat "$d/author/trial.forms" "$d/extension.forms" >"$out/Expanded.forms"
python3 scripts/forms.py emit "$out/Expanded.forms" >"$out/Expanded.lean"
python3 scripts/forms.py replay "$out/Expanded.forms" "$out/Expanded.lean"
cp "$d/alternatives/Branches.lean" "$d"/{Bridge,Correspondence,Recovery,Controls}.lean "$out/"
cp "$d"/{Readback,ReadbackCost,Uniform,ReadTree,TreeControls}.lean "$out/"
cp "$d"/{ListAnswer,FamilyAnswer,CountAnswer,AnswerControls}.lean "$out/"
lake env bash -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  cd "$1"
  for m in Branches Expanded Bridge Correspondence Recovery Controls \
      Readback ReadbackCost Uniform ReadTree TreeControls \
      ListAnswer FamilyAnswer CountAnswer AnswerControls; do
    lean -EhasSorry -j1 -o "$m.olean" "$m.lean"
  done
' _ "$out"
```
