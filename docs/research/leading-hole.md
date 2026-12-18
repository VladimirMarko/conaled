# Which marked letter can a parser consume?

[Study #1334](https://github.com/VladimirMarko/conaled/issues/1334).
Given a word w and prescribed letter a, a matching structural position
is an index i in Fin w.length with w[i] = a. The corresponding
[container hole](../../Applications/Containers/Calculus.lean) stores
the index and the letters at every other index.
[reconstruct](../../Applications/Languages/LeadingHole.lean) plugs a
back to recover w. In aa this works at either index.

## A boundary condition and a witness

A left derivative imposes i = 0. This forces w = a :: w.tail and
makes the position unique whenever it exists. Plugging b now gives
b :: w.tail. An empty word has no position, and a later matching
letter cannot rescue a mismatch at the head.

For a language P taking values in types, a residual at v remembers
the original word, the leading position, evidence that v is the
remaining suffix and the original parse. `consume` transports the
parse along the recovered word equality. The inverse marks the head
of a :: v and returns the given parse unchanged. The two maps are
inverse even for infinite or ambiguous parse types. `twice` reads a
then b and returns the parse at a :: b :: v. The structural hole
alone gives neither a preferred end of a word nor a parse.

## Multiplication

[The native split](../../Applications/Languages/Witnesses.lean)
already gives the concatenation equivalence. `Boundary.split` carries
the mark through that equivalence. If the left factor is empty, keep
its particular parse and put the mark on the right. Otherwise put the
mark on the left and keep the right word and parse. Each branch can
reconstruct the original marked concatenation.

The per-witness law `split_weight` only needs a multiplication. With
semiring weights and finite parse fibres, `weighted` sums over
the two branches of that same native equivalence, using the existing
[weighted concatenation](../../Applications/Languages/DecompositionBridge.lean)
on the remaining suffix. Taking one witness per word with its prescribed
weight recovers the [series law](../../Applications/Convolution/Series.lean)
for arbitrary series f,g in `series_rule`,

    δₐ(fg) = f([]) · δₐ(g) + δₐ(f) g.

The first product scales on the left. The other is convolution.
Even a zero coefficient may come from a witness, so this specialization
cannot reconstruct parse support from a series.

## Decision

In the [checked example](../../Examples/LeadingHole.lean), both factors
accept every word. The left has two tags. On a single letter the two
possible splits each contribute two parses. The [native parser](../../Applications/Languages/Parser.lean)
selects the nullable left branch with tag false. Its acceptance test
forgets that choice and unit weights give four. Keep the native decision
procedure for selecting one parse and the direct recursive series law for
computing coefficients. The boundary equivalence explains exactly what
structural information a residual needs. It does not implement a faster
parser or license selecting an arbitrary matching hole.
