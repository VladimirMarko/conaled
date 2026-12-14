# What can the next edit see?

A document contains a list of marks and a current style. The reader
sees just the list. Each mark records its own style bit. Try this
edit from an empty document.

```text
local (set bold ; stamp) ; stamp
```

Starting plain, we expect bold then plain. Omitting restoration
prints bold twice. Starting bold, the mistake goes unnoticed. The
[controls](../../../experiments/expressions/documents/style/StyleControls.lean)
prove this criterion for any initial list. The nested example starts
plain, sets bold, locally sets plain and stamps, stamps again after
leaving the inner scope, then stamps outside both scopes. Both stack
runs print `[false,true,false]`. Erasing all restoration prints
`[false,false,false]`.

## One suffix is enough

The [original proposal](workflow-trial/contract.md) used skip to
recover the rendered list and stamp to recover the style. **Stamp
alone recovers both.** Its result ends in the incoming style. Remove
that last mark to recover the old list. Skip alone cannot distinguish
two styles. These are results for arbitrary states, with the entire
ordered output visible.

For any fixed suffix, it suffices to check the two empty inputs to
decide whether that suffix distinguishes every pair of states. By
[the state laws](../../../experiments/expressions/documents/style/Styles.lean)
the suffix appends the word it would print on empty at the same
starting style. Its length is the number of stamps in the suffix,
independent of the input. Consequently one can always split the result
back into the incoming word and appended word. The appended word
identifies the starting style exactly when the two words printed on
empty differ. [The characterization](../../../experiments/expressions/documents/style/ObserveStyle.lean)
also determines how much state a comparison has to retain.

| Future observations | Coarsest equivalence preserving them |
| --- | --- |
| All edits, or just stamp | Same list and current style |
| No stamp in the suffix | Same list |
| Only the length rendered after each suffix | Same list length |
| All edits on reversed storage | Same state after decoding, ignoring the counter |

## Which laws does the compiler require?

Every finite list, bit and natural counter is legal. Decode by
reversing storage and dropping the counter. Every document has a
representative with count zero. No inverse can recover the original
count. Stamping prepends and increments. Restoration keeps the new
data and count and restores the old style. By induction the usual
count increases by exactly the number of stamps.

Adding another increment at each restoration still preserves every
rendered result under every continuation. The equation
`local p ; set b = p ; set b` holds directly because setting overwrites
the style. It holds on the original stored states as well. With an
extra increment the counts differ, even though the decoded equation
still holds. Conversely, simply deleting the outer local around an
edit preserves immediate rendering on all inputs, yet preserves all
later observations exactly when the body leaves the style unchanged.

The [lowering](../../../experiments/expressions/documents/style/StyleCode.lean)
uses a typed input slot, set and stamp primitives, a let for sequencing
and a restore primitive on a pair for local. It is correct for every
slot and any choice of the three operation meanings. Actual stack
execution preserves the tail. [Comparing two runs](../../../experiments/expressions/documents/style/AcrossStyle.lean)
also works for *every* common open first-order term on related
environments under identity interpretations. This checks the
operations including restore on independently supplied old and new
states. Shared omission of restore still leaves the runs in agreement.
The independent intended equation catches that error.

Which pairs do we actually need? Fix set, stamp and sequencing.
An alternative restore operation preserves every source action
**if and only if** it agrees whenever the new list extends the
old one by an arbitrary suffix, with either final style. Every edit
has this form by factorization. Conversely we can set the style and
stamp for each mark of any desired suffix, then choose the final style.
Apply correctness to that program and again to its local version to
force the equation. The action criterion also follows from agreement
of rendered results after arbitrary future edits.

Requiring the operation law on arbitrary pairs has a cost. A local
body never shortens the list. [Change restore](../../../experiments/expressions/documents/style/Reachable.lean)
to flip the saved bit when the result is shorter. Every source edit
still behaves correctly, even under composition and nesting. A
first-order caller can supply an old singleton and a new empty list
directly to the primitive. The general comparison then fails. This
separates an obligation of the stronger interface from the laws forced
by the edit language.

## How much is authored?

The [98-line input](../../../experiments/expressions/documents/style/style.forms)
uses the same reader, carrier quantification and generation predicate
pattern as [the edit project](edit-language.md). Here the author
defines two state transformers, decoding, comparison on every stored
state and equivalence by all generated suffixes. The author proves
preservation by five cases, proves sufficiency by congruence and
instantiates the suffix hypothesis at stamp to prove necessity.
No restore or induction primitive is added. The earlier [word
library](../../../Examples/WordLibrary.lean) gains reversal, its
equation on prepending a bit and cancellation of a final mark as
a pair equality. The existing product, equality, bit and natural
number operations suffice for the rest of this input.

This time [Lean](../../../experiments/expressions/documents/style/LinkStyle.lean)
supplies an independent grammar, recovers the chosen tree, and
connects both authored meanings to compiled runs for every generated
program. The author does not define the new target primitives or the
lowering. The earlier builder exposed literal suffixes at projections
from one input. Here the marks depend on the current state. No
impossibility result about other encodings follows. The host also
supplies the exact criterion for arbitrary single suffixes and the
reachable-state counterexample. A local is still a unary operation.
There is no source variable for the saved style.

## Replay

From the repository root in the development shell, run in Bash

```bash
set -eu
lake build Examples.ExpressionLibrary Applications.Stack.Comparison
d=experiments/expressions/documents/style
out=$(mktemp -d)
cp "$d"/*.lean "$out/"
python3 scripts/forms.py emit "$d/style.forms" > "$out/Styled.lean"
python3 scripts/forms.py replay "$d/style.forms" "$out/Styled.lean" --explicit > "$out/explicit.log"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for n in Styles ObserveStyle StyleCode AcrossStyle Reachable StyleControls Styled LinkStyle; do
    lean -EhasSorry -j1 -o "$n.olean" "./$n.lean" >"$n.log" 2>&1 ||
      { tail -30 "$n.log"; exit 1; }
  done
  cat StyleControls.log LinkStyle.log
' _ "$out"
echo "Evidence in $out"
```

Inspect `explicit.log` for the generation derivation, operations,
relation, printed proof terms and dependencies. The last two runs
both print `[true,false]` for the authored example.
