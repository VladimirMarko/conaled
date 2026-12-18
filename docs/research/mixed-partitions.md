# Smooth substitution on arbitrary mixed inputs

For [#1329](https://github.com/VladimirMarko/conaled/issues/1329),
let f be a smooth real scalar operation on m real inputs. Give each
input a coefficient for every subset of n independent labels, including
the empty subset. Write x(B) for the vector of m coefficients at B.

[The formula](../../Applications/AD/MixedPartitions.lean) for the
coefficient of the smooth evaluation on S is

    ∑ over partitions π of S, D^(number of blocks) f(x(∅)) [x(B) for B in π].

Use the increasing enumeration e of S. The Lean sum uses
`OrderedFinpartition` on the indices of e. The elements of a block are
increasing and blocks are ordered by their greatest element. This counts
each partition once. `enumerate` covers every Boolean selector,
`read_run` identifies the sum with actual evaluation and `empty_run`
returns f(x(∅)). The theorem includes zero labels and zero input arity.

## Why pure seeds suffice

[DualTower.block_runs](../../Applications/AD/DualTower.lean) evaluates
a composite on a base and independent first directions. An arbitrary
input to f may itself have higher terms. Two facts allow us to use that
result without supplying an inner smooth map as a new hypothesis.

1. [Interpolation](../../Applications/AD/TowerRestriction.lean) builds
   an inner operation for each input. A tower with last label ε splits
   uniquely as a + b ε. Extend the operations for a and b over the extra
   variable, multiply the latter by the last projection and add. The
   coordinate projections evaluated at zero on the standard basis are
   the generators. Thus every input is the value of a smooth operation
   on the same pure seed. No uniqueness of the operation is needed.
2. For an increasing embedding of labels, `restrict_exists` constructs
   a single smooth homomorphism with two properties. It reads the
   desired coefficient at the top of the smaller tower, and on pure
   seeds it selects exactly those directions. If the last label is
   absent, drop it. If present, extend the smaller homomorphism through
   the dual extension, preserving the last generator. Preservation
   of smooth evaluation now identifies every inner block run with
   the original input coefficient.

Apply the existing higher chain rule once to the interpolants on the
selected directions. The second fact eliminates every interpolant
from the answer. The proof uses increasing embeddings because the
tower presents its labels in order. It needs no symmetry argument
for arbitrary enumerations.

## Reuse and boundaries

* `partitions_face` says zeroing omitted generators preserves the
  coefficient when the queried labels are retained, with zero
  returned otherwise. A zero answer alone cannot recover the mask.
* `partitions_substitute` evaluates inside first. `nested` expands
  the inner answers as partition sums too. Both compare with the
  smooth algebra substitution law, so no reindexing of nested
  partitions is needed to establish equality of the real results.
* `partitions_full` recovers the iterated Fréchet derivative on pure
  seeds. On the same direction repeated n times,
  [DualTower.diagonal](../../Applications/AD/DualTower.lean) divides
  that result by n! to obtain the ordinary Taylor coefficient.
* `partitions_mixed` recovers the [double probe](../../Applications/AD/MixedEvaluation.lean).
  Base x, directions u and v, and mixed input w give
  D²f(x)[u,v] + Df(x)[w]. The second term survives even if u and v vanish.

[Three labels](../../Examples/MixedPartitions.lean) on a single
coordinate give four complementary pairs in a square. Each contributes
twice. With all coefficients one the answer is eight, including two
from the triple input paired with the base. With just base and triple
one the answer is two. A constant gives zero. Selecting labels 0 and 2
gives four. Composing two squares gives 64 at the full set, checked
against the nested partition expression.

For [#1330](https://github.com/VladimirMarko/conaled/issues/1330),
share the ordered block selections where they fit. Several blocks may
use the same input coordinate. The real sum forgets the individual
choices, so equality of these sums cannot by itself reconstruct
structural holes. Retain the shorter pure proof for independent seeds.
The interpolation argument concerns finite iterated real dual numbers.
It gives neither an arbitrary Weil algebra presentation nor a cost bound
for computing partition sums.
