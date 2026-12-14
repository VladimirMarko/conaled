# A control for scoped edits

The coordinator checked this control before comparing the independent
reports. The assessors received the document task without this solution.

[Snapshot](../../../../experiments/expressions/documents/Snapshot.lean) uses the first-order term language with a
single ground type. A document is a list of bits. A clip is a document
too. Save the first character, delete it, save the new first character,
then append the old clip followed by the new one. An empty document
yields an empty clip. Lexical scope needs three nested lets, including
one for the intermediate document.

[The stack compiler](../../../../Applications/Stack/Machine.lean)
gives the output on every input. A well-typed capture that uses the
new clip twice is indistinguishable exactly when the two clips are
equal, by cancellation of the common prefix and suffix. This includes
the empty document and documents beginning with a repeated bit. A
singleton detects the mistake. Reducing two compiled runs directly
by reflexivity at equal bits reached the default conversion budget.
Using compiler correctness for both versions made the examples small.

[Compare](../../../../experiments/expressions/documents/Compare.lean) stores a prefix and a reversed suffix. A
document can have many splits. Appending can modify the suffix while
leaving the prefix in place. Clipping can read both parts. The
[comparison theorem](../../../../Applications/Stack/Comparison.lean)
reduces preservation on arbitrary terms, contexts and stack tails
to three primitive proofs. The two targets agree on visible text.
No efficiency, cursor position or occurrence identity claim follows.

## What does the reader have to see?

[Observe](../../../../experiments/expressions/documents/Observe.lean) asks for just the first character of the
result, including whether it is absent. Agreement at that observation
after **every** compiled script is equivalent to initial agreement
on the entire visible text. Cutting the first `n` characters exposes
the character at index `n`. The converse uses the all-program
comparison. The proof also illustrates why it matters which scripts a
caller can run. Two texts with the same first character can differ
after one cut. Limiting access to only the initial observation changes
what the reader can distinguish.

This exercise uses Lean to define the vocabulary and both meanings.
The client also writes the scopes directly in the compiler's own
terms. It establishes a baseline for the author trial, without
testing a separate source reader or a new implementation of binders.

## Replay

Run in Bash from the repository root with the development environment active.

```bash
set -eu
lake build Applications.Stack.Comparison
out=$(mktemp -d)
cp experiments/expressions/documents/{Snapshot,Compare,Observe}.lean "$out"
lake env bash -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  cd "$1"
  for m in Snapshot Compare Observe; do
    lean -EhasSorry -j1 -o "$m.olean" "./$m.lean"
  done
' _ "$out"
```
