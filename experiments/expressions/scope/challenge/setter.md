# Setter report

I chose the change after checking the two baselines and the scope
library against the frozen snapshot
`0e3145dff4a288882c678df267e25b3ac8e5bc9e`. The same syntax now requires
two applications of a scoped body at related values and a concatenation
of their outputs. The inner local reads the outer value on both passes.
This makes the second outer pass depend on the whole first inner result.

## Independent check

For outer value t, the inner passes give y followed by t, then y followed
by two copies of t. Calling their concatenation B(t), the required word
is B(x) followed by B(B(x)). Reordering these two blocks preserves length
and the number of each bit. At two one-bit zeros both orders give 22 zeros.
At 0 and 1 the blocks are `10100` and `11010011010010100`, so even their
second bits disagree. The fault changes only the outer emission order.

`ScopeReference.answer` and `ScopeReference.swapped` use ordinary lists
for arbitrary words without hypotheses. The two controls check equality
and inequality of words. The additional literal checks fix length and
bit order on these samples. I checked `Reference.lean` with
`direnv exec . lake env lean -EhasSorry -j1` against the existing imports.
It has no dependency on an authored tree, generated translation or run.

## Feasibility and limits

In forms, `RelatedInputs` covers each fresh assignment separately.
The body comparison can be used again with the first related outputs.
Direct Lean has the same freedom in the body induction hypothesis over
environments. Both paths already combine two related results for append
and have `executes` for all tails. The reader exposes `Different` and
supports closed decisions. No additional primitive or recursion scheme
is required.

This tests repeated use of a scoped argument under a fixed binding
signature. Inlining may duplicate work. There is no cost or sharing
claim. I checked the independent calculation only. The comparison still
needs to connect each actual program and execution to that calculation.
