# When a scoped operation changes coordinates

For #1174, two authors of [imprint](extension.md) agree on what the
operation does, but choose different symbols and compute the number of
bound slots with different tests. Even identical counts leave room to
exchange the meaning of two variables. We can separate these choices.

## Reindexing the tree

[Alignment](../../../../experiments/expressions/alignment/Alignment.lean)
takes three pieces of data.

* Send each source symbol to a target symbol. This can forget distinctions.
* For each target child, find its source child by an equivalence.
* For that child, send each source slot to its target slot by an equivalence.

Renaming just the bound summand of each translated child preserves free
names. `lift_slot` commutes this renaming with substitution lifted under
the binder. This supplies the existing operation map's naturality law
once. Identity and composition give equal actions on open terms, using
function extensionality on the child families. The child maps compose in
reverse order and the slot maps compose forwards at the selected child.

[Canonical](../../../../experiments/expressions/alignment/Canonical.lean)
shows that the existence of the finite correspondence forces equal
widths. Preserving position order forces the equivalence induced by
that equality. For this choice the renaming agrees with transporting the
entire child along equality of widths. Even with reflexive equality the
renaming of a variable-sized tree needs `Expr.rename_id`. The transport
reduces immediately there. A genuine permutation has executable content
that the width equality alone cannot supply.

[Target](../../../../experiments/expressions/alignment/Target.lean)
pulls back a checked interpreter and compiler together. A child handler
precomposes its environment with the slot map. Its local comparison
law follows by looking up related values at corresponding positions.
The lowering proof generalizes over scope and slot assignment and
uses extensionality for the functions supplied to each handler.
It gives equality of target terms before execution. To compare with
another implementation we must still establish that the pulled-back
actions are the ones it uses.

## Costs and traps

[Imprints](../../../../experiments/expressions/alignment/Imprints.lean)
compares the ordinary signature with the sum, then the installed sum
with the project author's signature. For both comparisons we prove
equality of meanings for arbitrary open terms and environments and
equality of assembled machines on every two-input term. The direct and
compiler actions agree by cases on the outer symbol and reduction.
Canonical proves equality of the operation maps themselves against
both old adapters.

The following counts cover just the contiguous map definitions through
the final field, excluding trailing blank lines. They omit the action
comparisons, clients and imports.

| Route | Previous | With alignment |
|---|---:|---:|
| [Ordinary to sum](../../../../experiments/expressions/extension/Compare.lean) | 5 lines | 10 lines |
| [Installed sum to author](../../../../experiments/expressions/extension/Installed.lean) | 13 lines | 10 lines |

The ordinary adapter already had a one-line naturality proof. On the
installed side we can drop reconstruction by nested finite cases and
its naturality proof. We still split two indices to prove the widths
equal. The shared implementation takes 75 lines for syntax and 70
for interpretation and lowering, including imports and laws. Use it for
repeated comparisons needing these laws. The shorter ordinary definition
remains attractive for a single map.

[Move](../../../../experiments/expressions/alignment/Move.lean) exchanges
the two slots of the body of weave. Repeating the change cancels for
every term over any base extended by this operation. The composition
also cancels after arbitrary open substitution. Adjusting the handlers
by the same exchange preserves meaning and code. [Selection](../../../../experiments/expressions/alignment/Selection.lean)
instantiates the cancellation law on the actual generated second layer
and checks both selected inclusions against the original shared program.
The ordinary and project bases do not reduce to the same signature.
Parameterizing the proof by the base avoids an identification between them.

Without the handler change the example emits `[a,c,b,a]` instead of
`[b,c,a,b]` on any input starting with three bits a, b, c. The tails
agree. Equality holds exactly when a and b coincide. Both versions
also reject the tested shorter inputs. Merely observing that all requested
slots exist, or replaying the example on equal draws, misses the error.

## Replay

Follow the [extension instructions](extension.md#replay) with fresh
matching sources. Keep the two draw directories and set `extension`
to the last printed evidence directory.

```sh
bash experiments/expressions/alignment/replay.sh "$base" "$challenge" "$extension"
```

The [runner](../../../../experiments/expressions/alignment/AlignmentRun.lean)
compares three compiled machines on five inputs. The replay also checks
that Lean rejects offering the empty identity as a slot equivalence
from the body to a source child. Only that typing judgment is submitted,
so later uses of an ill-typed definition cannot mask the diagnostic.
The same trust in supplied artifacts as in the extension replay applies.
