# Following an occurrence across queue edits

For [#921](https://github.com/VladimirMarko/conaled/issues/921), keep
the [named cursor language](cursor.md) and both queue layouts.
Change the model in which the same typed program runs.

Select the first 7 in `[7,8,7]`. A rotation and a deletion followed
by appending 7 both produce `[8,7,7]`. The ordinal policy returns
position 0 in both cases. Following the occurrence gives different answers.

| Program | Occurrence result | Reason |
| --- | --- | --- |
| Rotate | live 2 | The marked item moved to the back. |
| Drop and push 7 | deleted | The new 7 has no mark. |
| Rotate, drop and push 7 | live 1 | Deletion removed the 8. |

## Run both models

In the project shell run the following commands. The two executables
share the same parser and typed terms. Each prints a Lean theorem for the
two runtime layouts.

```sh
set -e
lake build Examples.OccurrenceLayouts
out=$(mktemp -d)
for cmd in NamedCursor NamedOccurrence; do
  lake env lean --run scripts/$cmd.lean input q 7,8,7 at 0 let q rotate q return q > "$out/$cmd.lean"
  cat "$out/$cmd.lean"
  lake env lean -EhasSorry "$out/$cmd.lean"
done
python3 scripts/test-named-occurrence.py
```

Change the first `Status.live 2` to `Status.live 1`. The payload at
both positions is 7. The checker still rejects the altered theorem.
Try replacing `let q rotate q` by `let q drop q let q push:7 q`.
The [occurrence command](../../../scripts/NamedOccurrence.lean) reports
`Status.deleted` in both layouts. Reusing q on a right-hand side sees
the previous binding. Returning an earlier branch of the computation
can still select that branch's occurrence.

## What survives?

[The specification](../../../Applications/Sequences/OccurrenceCursor.lean)
marks exactly the selected list position before evaluating any edits.
A bit per item suffices for one original selection. Selecting the end
sets a separate boundary flag and marks no item. Rotate moves the pair
of value and flag. Dropping discards a pair. Enqueue appends an unmarked
pair. A scan of the result finds the live mark or reports deletion.
The boundary always denotes the **current** length, even after emptying
and refilling the queue.

The runtime uses its existing physical queue plus a status. A live
positive ordinal decreases on deletion or rotation. A live zero becomes
deleted on deletion and moves to length minus one on rotation. No edit
turns deleted into live. The boundary remains the boundary. The output
uses a separate constructor for each case. `position` maps them back to
an optional number when a client needs it.

`Tracks` relates the initial optional value, runtime status and independently
marked queue. In the live case the tagged queue must consist of an unmarked
prefix, the original selected value with a mark, then an unmarked suffix.
The current ordinal equals the prefix length. `survival` in the
[named client](../../../Examples/NamedOccurrence.lean) recovers that whole
decomposition, the value at that ordinal and the residual list in
[the positional choices](../../../Applications/Sequences/Occurrences.lean).
Membership among positional choices alone could forget which copy was
chosen. The ordered decomposition keeps the distinction.

## Where does the work go?

* **Author.** Supply a marked interpretation and a runtime update for
  each primitive. The [simulation](../../../Applications/Sequences/OccurrenceCompilation.lean)
  needs the ordinary FIFO simulation and agreement of the representation
  size with list length. The latter justifies wraparound. The two layouts
  reuse their original encoders and size proof. Neither a value equality
  test nor a unique physical address is required.
* **Compiler.** The existing relational compiler lifts these primitive
  proofs to any typed program from one input queue to a queue. The relation
  fixes the original token across all branches. The runtime status contains
  no payload or list of tags. The named wrapper supplies the initial value
  as a relation parameter. There is no allocation or erasure claim for the
  host implementation.
* **Checker.** `replay` identifies both emitted answers with the result
  of interpreting the same parse against the marked list. The
  [executable test](../../../scripts/test-named-occurrence.py) checks
  replay and tampering. Lean validates the theorem about those tokens.
  Parsing defines their meaning. Process execution and correct printing
  are separate concerns.

## Is another primitive necessary?

The existing rotation suffices in this model. As an alternative,
`expanded_eq` saves the head value and one bit indicating whether the
head was selected. It deletes and appends with the ordinary commands,
then restores a saved selection at the end of the intermediate tail.
The expansion takes place in the implementation, where head and size
are available. The named grammar alone has no head observation or
operation to restore a mark.

The third route adds a dedicated `moveHead` to the typed signature.
It uses the expansion as its implementation. `old_compile` retains the
interpretation of old terms **in the occurrence model**. `erase_preserves`
compares every program using the extra operation with a translation
replacing it by rotation. The [layout controls](../../../Examples/OccurrenceLayouts.lean)
combine it with an old enqueue. No extra spelling is needed by the parser.

Two obstructions delimit the result. With a singleton queue, deleting a
selected head and deleting an unselected head after an earlier loss both
leave an empty queue and deleted status. Even saving the head value cannot
distinguish them (`no_restore`). With two equal entries, doing nothing
and rotating have identical ordinal observations given the same initial
state. Their surviving positions differ (`no_conversion`). Keeping only
the final ordinal also loses a boundary clipped during deletion and
followed by enqueue. These arguments concern the specified observations.
They impose no identity policy on other languages or on physical storage.
