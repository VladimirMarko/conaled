# Which summaries can an edit express?

The [design exercise](workflow.md) proposed keeping a document as two
words of bits. Start with heading `[0]` and body `[1]`. Append 1 to
the heading, copy the resulting heading into the body, restore the
heading and append 0 to the body. The output is `([0],[0,1,0])`.

**Exactly three pairs of origins are expressible.** The two outputs
can both start with the old heading, both start with the old body, or
start with their respective inputs. Append any fixed suffix to either
output independently. Simultaneous exchange lies outside the grammar
even though the row compiler accepts it.

## How to reproduce the calculation

The [source](../../../experiments/expressions/documents/rows/Edits.lean)
has skip, append one bit to a field, copy from a field, sequencing
and temporary heading. Scope restores only the heading after running
the body. No source name refers to a saved value. The input words may
have any length. The fold is parameterized by the operation for
appending a bit to a field value. Any function preserving that operation
commutes with every edit by induction. Even restoration just projects
the original heading and the resulting body.

Run this fold twice. First append to ordinary words. Then append to
the suffix of a [row](../../../experiments/expressions/documents/rows/Rows.lean)
with a fixed origin. Start with two identity rows. Looking up each
row in any document preserves append by associativity, so the induction
gives the desired comparison. The example reduces to rows (heading,[])
and (heading,[1,0]).

Rows also work independently. Substitute rows into rows for sequencing.
Restore by replacing just the heading row with its original identity.
Each output on the marker input reveals its origin with the first bit
and its suffix with the rest. Thus one run determines the pair of
rows. It determines a function only with evidence that the function
decodes from rows. A constant function returning the expected result
passes this test and fails on the empty document.

## What remains visible?

[Recovery](../../../experiments/expressions/documents/rows/Express.lean)
uses the three origin pairs. They remain closed under composition.
Restoring the heading always fixes its origin. Conversely use skip
or one copy to obtain the required origins, then append the suffixes.
The constructor `realize` takes a proof of this condition. Its result
recovers the action on every document. An erased write and skip have
identical rows, so attempted write counts require additional evidence.

The [controls](../../../experiments/expressions/documents/rows/Controls.lean)
check an early restore, the wrong copy, nested scopes, observing a
leaked heading after a copy, the forged constant, exchange and a
nonempty stack tail. The copy mutation passes on `([],[1])`. Restoring
the heading separately for each edit in a sequence can change the body.

The [compiler](../../../experiments/expressions/documents/rows/Stack.lean)
projects the selected input and emits one primitive per suffix bit
in the first-order term. Pair the terms and use the existing
[stack target](../../../Applications/Stack/Machine.lean) through
the [word operations](../../../Applications/Stack/WordCode.lean).
`end_to_end` combines the fold comparison, term denotation and
stack correctness for arbitrary typed tails. The result concerns
final documents. Even the order of writes could differ in the target.
No instruction interprets an edit. List append remains a host operation.

## Replay

Run in Bash from the root in the development environment.

```bash
set -eu
lake build Applications.Stack.WordCode
out=$(mktemp -d)
cp experiments/expressions/documents/rows/*.lean "$out"
lake env bash -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  cd "$1"
  for m in Edits Rows Express Stack Controls Demo; do
    lean -EhasSorry -j1 -o "$m.olean" "./$m.lean"
  done
' _ "$out"
```

[Demo](../../../experiments/expressions/documents/rows/Demo.lean)
prints the worked example, the same answer with a preserved tail and
the exchanged fields. Lean supplies the input syntax, typing, induction,
proofs, compilation calls and execution. This direct baseline gives
the [author project](https://github.com/VladimirMarko/conaled/issues/987)
a target to reproduce. It measures no independent author performance.
