# All crossings, including the empty draft

In [the weaving trial](held-out.md) an author asked for a family of rows
as the observation of one section. The [failed request](../../../experiments/held-out-language/author/probes/Whole.lean.fail)
expects a height and a function returning a strip at every row. The first
obligation fails at `u.observe x`, which returns a size and *one* element of
that size. This says nothing about encoding whole drafts as numbers.

For [#922](https://github.com/VladimirMarko/conaled/issues/922) keep the
author's case unchanged. Start with a section at an **open** row and
column. Abstract first over columns, then rows. At height zero the outer
function has empty domain. No default crossing is required.

## Which representation earns its cost?

| Route | Setup | Work for the weaving author |
|---|---|---|
| [Original host family](../../../experiments/held-out-language/author/Trial.lean) | Define the nested function type and build legal points by hand. | Two lambdas in `run`. Prove equality after substitution by comparing heights and all cells, using the substitution lemma and two lifts. Two uses of function extensionality lift a local interpretation law. |
| [Display product](../../../SquareKit/FirstOrderFamily.lean) | One library equivalence between sections on an extension and sections of its product, with reindexing laws. | Name the cell and row families. Apply `curry` twice. The result agrees by reduction, so reuse the original whole-draft substitution proof. `translate` applies `map_curry` twice with explicit families. |
| [Tagged table](../../../Applications/Memoization/Dependent.lean) | Given a representation of ordinary functions, store the key with its value and prove alignment. | Tabulate the rows and use uniform slots inside each row. Prove stack correctness at the height and open crossing, then apply two lookup laws and function extensionality. Reuse the family results after decoding. |

The [three-way comparison](../../../experiments/held-out-language/Families.lean)
keeps the host route shortest for a single hand-written draft. The library
pays for a reusable statement about an arbitrary result type that can
depend on the entire point. The table adds a representation contract.
None of the three measures allocation or speed. In particular a lookup
in these nested products can visit earlier slots. [#923](https://github.com/VladimirMarko/conaled/issues/923)
asks when a smaller implementation is justified.

## What transfers?

* `Family.Product A B` assigns all values of `B` under the executable bound
  `A`. Application is ordinary dependent function application. `apply_curry`
  computes at a legal index and `abstraction` supplies both inverse laws.
  Reindexing needs a map preserving valid environments. Bound evaluation
  commutes with substitution. The lifted map fixes the extra index, so
  `change` transports along equality of the **extended point**.
  `curry_reindex` and `change_map` cover sections and fiberwise functions.
* Interpretation changes preserve the index, and the comparison on the
  substituted side must be pulled back along that same lift. Pointwise
  composition gives `map_comp`. For weaving, preservation on the two
  crossings gives the whole thread-to-lift-to-card comparison at every
  reindexed input. A change of height or row shape needs another argument.
* [Guarded choices](../../../Examples/ChoiceFamilies.lean) use a different
  bound. The first choice determines whether there are one or two second
  choices. The second determines whether the answer lies in a singleton
  or in a fiber of size input plus two. `recover` returns the old packet
  for every legal pair. `change_picks` specializes substitution and
  `change_values` commutes it with forgetting size for **any** family of
  picks at the substituted input.
* Within a fixed layout, `Dependent.meaning` identifies aligned tables
  with functions. Matching all answers entails equality by `Dependent.ext`.
  The two layouts in `same_answers` and `different_storage` swap two slots.
  Their first stored keys differ even though every lookup agrees.

The stack target runs the original count language, including parity.
Lean enumerates the indices, tabulates, and decodes. `execute_eq` compares
the entire dependent result, while `table_card` checks the composed
interpretation after substitution. The closed controls check the empty
draft, complete three- and four-row outputs in opposite orders, and a
repair with row and column read separately. This provides a library
interface for semantic families. [Counted traversal](traversal.md)
subsequently compiles the enumeration for executable bounds and first-order
leaves. Source definability of arbitrary Lean functions remains open.

## Replay

Run in the project shell. The frozen script checks the original comparison
and requires the original type mismatch. Its first line identifies the
temporary directory containing the author's compiled module.

```sh
lake build Examples.ChoiceFamilies Applications.Stack.Machine
src=experiments/held-out-language
log=$(mktemp)
lake env bash "$src/replay.sh" > "$log" && cat "$log"
out=$(awk 'NR==1{print $NF}' "$log")
lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean -EhasSorry "$2"' _ "$out" "$src/Families.lean"
```
