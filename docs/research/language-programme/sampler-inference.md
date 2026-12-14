# Inferring a sampler for a particular crossing

[Issue #939](https://github.com/VladimirMarko/conaled/issues/939)
asks whether the compiler can recover the proof needed to
[store two columns](sampling.md). All programs below run without
annotations. The same operation, highlighting exactly 2, admits
sampling on the row and prevents it on the column. On the column
we can still sample if the enclosing program discards the result.

## How a report earns a proof

Run the [paired interpretation](../../../SquareKit/FirstOrderPaired.lean)
at columns j mod p and j. Each product leaf holds a pair. The two
interpretations may even have different base types. Here both use
the ordinary operations on naturals. `eval_zip` proves that projection
recovers both runs. This is a proof device. The analysis itself needs
no concrete row or input.

The [analysis](../../../Applications/Stack/Sampling.lean) starts with
equal inputs and row and equal residues for the column. Each leaf can
report equality, agreement modulo p, or no information. The primitive
author supplies a transfer function, a proof that it preserves this
relation and a display name. The [relational compiler](../../../SquareKit/FirstOrderComparison.lean)
then handles every well-typed term, including variable sharing, products,
projection and binding. Only a final equality earns the optional
certificate. Clipping a width to p still requires a primitive with
a checked equation. The generic period is d+1.

The [weaving instance](../../../experiments/held-out-language/Inference.lean)
takes p = 2. In `repeatUse` a let binds input + row + column. The six
entries in the report are as follows.

| Primitive | Inputs | Output |
|---|---|---|
| Add input and row | equal, equal | equal |
| Add column | equal, residue | residue |
| Double the bound count | residue, residue | residue |
| Square and add one | residue | residue |
| Add the bound count | residue, residue | residue |
| Take parity | residue | equal |

The checker recomputes this report from the current term and compares
the result and the ordered primitive entries. Names describe the rules.
Their semantic justification comes from `Rules.valid`. The report is
neither a unique source identifier nor a portable proof. Two terms
can give the same report. Each accepted proof is about the current
term, interpretation and period. Doubling the input adds a seventh
step in the let initializer under the row and column binders. The
body uses only the bound count and stays unchanged. A separate
example doubles a free input inside a let body while retaining the
local column binding. The old six-step report fails on the changed initializer.
Reanalysis produces the same sampler as transporting the original
one. `change_input` checks the entire expanded array.

## Limits of this analysis

The inferred row and inverted-square samplers coincide with the
earlier hand-written ones. Editing the row use to the same-typed
column use rejects both the old report and the new candidate. Here
the rejection is necessary by `no_period`. Discarding this result in a
let still logs its calculation. The surviving expression has its own
equality proof. `same_output` and `reads` cover all heights, legal
reads and out-of-range requests for either decision.

There are false negatives. Bind the highlighted column bit, add it
to itself and take parity. Both occurrences have unknown value in
the analysis. It misses that the sum is even. `cancellation` proves
this directly and `missed` gives a valid sampler. The full fallback
remains correct. Recovering that optimization would require tracking
more than a residue fact per input, or supplying a separate proof.

## Counting the work

At height four, charge one unit per primitive transfer during construction,
one per transfer during replay, one per materializer primitive and one
per reader operation under the [existing tariff](sampling.md).
`dispatches` proves the first two counts separately on every term.
These counts exclude wiring, list allocation, report comparisons and
Lean proof checking. They measure no wall time.

| Crossing | Build report | Recheck | Full build | Chosen build | Successful read |
|---|---:|---:|---:|---:|---:|
| Highlight row | 2 | 2 | 28 | 26 | 4 |
| Highlight column | 2 | 2 | 28 | 28 | 3 |
| Discard highlight | 3 | 3 | 38 | 33 | 4 |
| Double highlighted bit | 4 | 4 | 48 | 48 | 3 |
| Invert square | 4 | 4 | 48 | 40 | 4 |
| Reuse bound count | 6 | 6 | 68 | 54 | 4 |

Full rows cost three per successful read. For the last term,
`profitable` shows that after preparation, sampling wins for zero
or one read at row 2, column 1. At three reads it loses 78 to 77.
A compiler can use this proof of permission independently of the
decision to spend time preparing or using a sampled representation.

## Replay

Run the [earlier commands](sampling.md#replay) in one shell.
Then use its temporary directory and compiled modules.

```sh
lake build Applications.Stack.Sampling
cp "$src/Inference.lean" "$out/"
lake env bash -c 'cd "$1" && LEAN_PATH="$PWD:$LEAN_PATH" lean -EhasSorry Inference.lean' _ "$out"
```
