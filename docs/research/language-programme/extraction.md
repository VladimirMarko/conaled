# A disputed output as a source program

[Issue #980](https://github.com/VladimirMarko/conaled/issues/980)
makes the [least comparison](forced.md) explain itself. Supply the
initial pairs, the two destinations and the disputed output pair.
For the ordinary comparison the query succeeds exactly when a
common source term can produce that pair. Each success supplies
the term via a tree, with one variable available per initial pair.

## Replay

Run the following from the project root in Bash.

```bash
set -eu
lake build Examples.ExplanationControls
out=$(mktemp -d)
cp experiments/interpretations/{Turn.lean,Forced.lean,ExtractTurn.lean,turn.maps} "$out/"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for name in Turn Forced ExtractTurn; do
    lean -EhasSorry -j1 -o "$name.olean" "$name.lean"
  done
' _ "$out"
```

[ExtractTurn](../../../experiments/interpretations/ExtractTurn.lean)
reports `@turn((#0,#1))` in both modes and lists the variables from
index zero in order. The inputs (0,0) and (1,1) deliver (3,1).
The search uses the pullbacks of the two interpretations. It never
reads the previously supplied proof tree. This term agrees with the
earlier explanation. Another enumeration may find another term.

## Finding evidence

[FiniteExplanation](../../../SquareKit/FiniteExplanation.lean) adds
a table to the same finite expansion. Each table entry contains an
operation tree and a proof that its fold gives the key. A list covering
the operation type and a list covering the carrier specify a search
order. Repetition is harmless. Each initial element gets its own leaf.
At a strict expansion, reuse old entries. For a new element enumerate
operations and tuples over the previous set until an application
with the requested result is found. Membership in the new set proves
that this search succeeds. There is exactly one tuple of length zero
even if the set is empty.

* With caching, materialize a list of entries at each strict growth
  step. Lookup scans that list. Children of a node are functions of
  a finite index and may still be evaluated on demand.
* Without caching the entry function keeps the previous table and
  searches for a producer only on lookup. A repeated subquery may
  redo that work. Both routes compute the closure. The optional
  query first tests membership and positive answers also traverse
  expansion to build the table. No constant-time access is assumed.

`query_iff` proves success exactly on membership. `query_eq` proves
equality of the two optional answers, including their trees, for fixed
enumerations. This proof uses exact lookup in the materialized table.
No claim of minimum tree size or faster execution follows.

## Interpreting an explanation

[ForcedSource](../../../Examples/ForcedSource.lean) constructs a typed
context and two environments. The same slot names related elements
on both sides. A tree fold substitutes variables for leaves and
packs each operation's arguments as unit, a single term or a pair.
The resulting first-order term evaluates to the tree's fold.
`run_source` proves that running its compiled interpretations yields
the requested outputs and preserves both arbitrary stack tails.
`recover_iff` relates executable success to the existing existential
contract, which allows any context.

The [controls](../../../Examples/ExplanationControls.lean) include a
closed constant from empty inputs, two different carrier sizes and
a missing output. The three seeds (0,0), (1,0) and (1,1) force
(0,1) only when labels are required. The extra operation completing
that rectangle appears at the root of the label explanation. The
ordinary query fails. A label tree has a different operation type
and cannot be passed to the source translator.

This library takes typed inputs. File binding, separate certificate
replay, policy checks and cost measurements belong to
[#966](https://github.com/VladimirMarko/conaled/issues/966).
