# Recovering an experiment from its successful histories

[Issue #971](https://github.com/VladimirMarko/conaled/issues/971)
keeps the [author's definitions and direct control](histories.md).
At one instance **two generated computations are equal exactly when
their full ordered lists of successful histories and results agree**.
This suffices to replay different event handlers. It cannot determine
which variable occurrences the author wrote.

## A test that separates the claims

Bind a choice of false and true. On true emit a public event, on false
return immediately. Under that second binder read the outer slot.
The two outcomes in order are an empty history paired with false,
then a public event paired with true. Swap only the two results.
The list of histories and the unordered results survive the swap.
The observation detects the error.

The [controls](../../../experiments/expressions/histories/Controls.lean)
also show that binding to failure drops a preceding public event.
The author's own alternative has two different histories with the same
result. Hiding leaves two identical entries in the list. Counting only
distinct successes would lose one.

## From simulation to actual lists

Use a list of pairs of a Boolean word and a Boolean result. The
answer type is **functions from such lists to such lists**. Failure
is identity, choice composes left after right and collection prepends
the current pair. Applying the answer to the empty list gives all
successes in order. These choices matter. Projection onto the first
branch was also permitted by the abstract simulation.

The [bridge](../../../experiments/expressions/histories/Bridge.lean)
uses the author's checked declarations in three steps.

1. `erases_iff` identifies the authored relation with filtering out
   false events. The filter equation is closed under the author's
   three rules. Conversely, append one event at a time to obtain a
   derivation of each filter equation.
2. `represented` instantiates the author's generation principle.
   Running any observer on a generated experiment equals a right fold
   over the actual collection with the same updates and initial word.
   The accumulator is arbitrary. This strength lets choice append
   both lists and lets sequencing fold the body at each actual result
   and history.
3. `observation` uses the author's `allGenerated` with two observers.
   One collects after filtering and one collects directly. They agree
   on related histories and equal bits by step 1. Step 2 identifies
   the first answer at the empty accumulator with filtering the actual
   full list. Thus filtering the full collection equals collecting
   directly with the private event skipped.

This proof applies to **every** member of the chosen class. It uses no
hypothesis about a source program or the direct interpreter.

## An independent grammar and a converse

The [scoped grammar](../../../experiments/expressions/histories/alternatives/Branches.lean)
interprets slot reads, constants, failure, events, choice, tests and
sequencing by recursion. The [comparison](../../../experiments/expressions/histories/Correspondence.lean)
encodes those constructors with the author's operations. Lean performs
Boolean case analysis on the environment and extends it under a binder.
The code proves membership for every program and environment. It proves
`meaning` for arbitrary word updates, continuation, initial word and
accumulator. Each history in the direct run specifies which updates to
apply from left to right before calling the continuation. Appending the
actual events specializes this to the full list. The two proofs of
hiding then identify the visible lists.

The [converse](../../../experiments/expressions/histories/Recovery.lean)
uses the generation principle again. Build a representative at every
ambient depth, independent of its existing slots. An authored event can
return either bit. Sequence a direct event with a constant to obtain
that bit. For a bind, take representatives of both continuation cases
one level deeper, then test slot zero to choose between them. This
proves existence in Prop. It supplies neither a parser nor the original
tree. In `different_sources`, reading a slot and testing it to return
the corresponding constant produce equal functions at every environment.

The theorem `replay` applies `meaning` to a representative. For a new
interpretation, choose the two word updates and the observer. No new
program induction or reader change is needed. In the controls a single
application of `replay` uses reversal for private events and duplicating
the current word for public ones. The example starts with a nonempty
word, rewrites by the saved collection and checks the new list.

By function extensionality this yields `eq_iff`. Generation is essential.
The author's reset instantiated here agrees with returning false on
the empty initial history. They differ when started on a public event.
Consequently reset cannot be generated at this instance.

## Limits and replay

The author supplied the closure conditions, program, membership and
simulation in the unchanged reader. The independent grammar, fold
representation, encoding, converse and replay proofs are additional
Lean work. The result concerns this answer type, failure and choice.
It says nothing about matching implementations chosen independently
at other answer types. It also relies on the actual generated Lean
declarations. The translator's own replay checks which bytes it emits.
It cannot detect a consistent mistranslation by itself.

From the project shell, use a fresh directory so each standalone import
selects the file just checked.

```bash
lake build Examples.ExpressionLibrary
set -eu
d=experiments/expressions/histories
out=$(mktemp -d)
echo "$out"
cat "$d/author/trial.forms" "$d/extension.forms" >"$out/Expanded.forms"
python3 scripts/forms.py emit "$out/Expanded.forms" >"$out/Expanded.lean"
python3 scripts/forms.py replay "$out/Expanded.forms" "$out/Expanded.lean"
cp "$d/alternatives/Branches.lean" "$d"/{Bridge,Correspondence,Recovery,Controls}.lean "$out/"
lake env bash -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  cd "$1"
  for m in Branches Expanded Bridge Correspondence Recovery Controls; do
    lean -EhasSorry -j1 -o "$m.olean" "$m.lean"
  done
' _ "$out"
lake env lean -EhasSorry experiments/dependent-elaboration/Predicate.lean
```

The last command isolates a [proposition alias issue](../dependent-elaboration-cases.md#substituting-through-a-proposition-alias-971)
encountered when consuming the author predicates.
