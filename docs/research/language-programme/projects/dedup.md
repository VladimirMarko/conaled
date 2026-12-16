# Erasing dead components under a fixed stack interface

Use [literal selection](../partial.md) when the selected syntax matters.
For pure total operations and the existing universal support test,
[`narrowCode`](../../../../Applications/Stack/DemandCompiler.lean)
can delete bindings and parts of products. On an already available term
use `cleanup` directly. Keep [compact](../compact.md) for shape preservation.

## One shared analysis

1. Record availability forwards using the partial semantics. A base leaf
   can be absent. Unit leaves can still require construction.
2. Request the entire public result. A projection demands just its side.
   A pair combines environment requests. A let first plans its body.
   Use the union of requests on the newest variable to plan the definition
   once, skipping that planning if the slot is dead.
3. For a demanded call, keep it if the operation is available and the
   entire argument is present. Demand the whole argument even if only one
   result is read. For an unusable call every requested leaf must be unit.
   Emit only that contracted tree. A used, available unit call on complete
   inputs stays in the program.
4. Rebuild under the [stored layouts](../../../../Applications/Stack/Demand.lean).
   A variable can contain more than an individual request. Inputs and
   retained primitive outputs keep their full layouts. A pair constructor
   with one requested side disappears along with its matching projection.
   A variable crosses fewer slots when an intervening let disappears.

The [plan](../../../../Applications/Stack/DemandPlan.lean) accepts any
covering layout. Its output records the actual layout and proves evaluation
equals the corresponding projection of the source value. This invariant
allows two disjoint consumers of one variable. Full demand recovers the
original type. No missing base component needs a fabricated value.

## Guarantees and the obstruction

For every supplied provider, `executes` identifies the result through
collection of the original partial evaluation and preserves the saved tail.
`compare` gives execution equality with cleanup after compact, including
on the empty carrier where the missing constant cannot be supplied.
Neither route increases any nonnegative dispatch tariff depending on
the symbol alone, counting both stages in the comparison by transitivity.
The [charged call control](../../../../Examples/DemandSupport.lean)
changes one dispatch to zero, excluding preservation of exact bills.
Observable effects or failure would need additional justification.

Cleanup never increases stack instructions relative to its input.
Direct translation bounds instructions by the **original** count plus a
sum over failed calls still demanded. Each such call owes at most
max(0, 8(L − 1) − 1) extra instructions for L requested unit leaves.
Pairing costs seven on top of the children. Thus constructing these units
costs 1 + 8(L − 1). The source paid at least two for argument and call.
A discarded subtree incurs no allowance.

Universal instruction nonincrease fails. On a single unit input a missing
primitive returning a pair of units costs two instructions including its
argument. It passes the support test. Every restricted term of that result
type requires at least nine instructions under the same compiler. A
term shorter than nine here must have unit type. Pairing and binding each
need at least nine, projections require an even shorter product, and no
primitive remains. Both translations attain nine. Demand just the left
component and both need one.

## Replay

Run `bash experiments/expressions/dedup/replay.sh` at the root. This
includes the earlier tests. Each entry here gives term nodes and compiled
instructions. Both cleanup of compact and direct translation attain the
last column on these examples.

| Source | Original | Compact | Either final route |
|---|---:|---:|---:|
| Author's unused branch | 10 / 22 | 8 / 20 | 5 / 11 |
| Dead binding, 256 base leaves plus unit | 4 / 11 | 515 / 2058 | 1 / 1 |
| 64 shared doublings and a discarded component | 325 / 1099 | 324 / 1098 | 321 / 1089 |

The [author check](../../../../experiments/expressions/dedup/Pruned.lean)
returns the original restricted recipe exactly. The installed handler
was already identical, so there is no downstream execution saving here.
In the separate shared load example two projections read opposite parts
of one opaque result. Both routes retain one load and reduce the count
from 31 to 20 instructions, compared with 30 for compact.

Term nodes count syntax occurrences, excluding types and variable depth.
They measure intermediate and final tree sizes. Compact followed by cleanup
builds the intermediate tree. Direct translation avoids that tree but still
processes its source, including availability marks for discarded parts.
The support test is a separate obligation. Compiling and counting emitted
instructions are additional traversals. Frames can span the full context,
and unions can visit every requested leaf. A sequence of nested lets can
therefore require quadratic preparation even if the final term is tiny.
No measurements here estimate heap bytes, proof checking time or native
execution latency.
