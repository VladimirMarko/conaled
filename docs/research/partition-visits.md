# When do visits determine blocks?

[Study #1330](https://github.com/VladimirMarko/conaled/issues/1330).
Suppose three differentiation labels visit A, B, A in that order.
Either the first and last belong to one block, or all three belong to
separate blocks and two blocks chose A. The distinction matters even
for a smooth function of a single real.

## A reversible change of indices

[Visits.regroup](../../Applications/Containers/Visits.lean) gives an
equivalence between

* a partition of Fin n with a coordinate assigned to every block, and
* a word of n coordinates with a partition refining its equality classes.

Read the coordinate of each label's block. Conversely, each block is
nonempty. Read its first member's coordinate. Compatibility makes the
choice of member immaterial, proved in `label_emb`. The partition retains
the increasing embeddings and the original order of labels. Both sides
admit the empty partition and empty word. Only summing over choices
requires finite coordinates.

The [existing classification](../../Applications/Containers/Blocks.lean)
picks the equality classes of the word. `coarser` shows that every
compatible block lies within such a class. `maximal_iff` shows that a
compatible grouping contains every equal pair together precisely when
the block labels are injective. In this case `unique` identifies the
whole labelled partition with the existing inverse.

## Three observations

**Plugging.** In [container composition](../../Applications/Containers/Composition.lean),
an injection into I × J visits distinct pairs. The outer word can
repeat. Its equality classes identify the distinct selected positions
of I. Inside any one block the positions in J are distinct by `inside`.
The same inner position can occur under two different outer positions.
`structural` recovers the outer classification alongside the existing
nested plug. Keep `Higher.compose` and its inverse for reconstruction
of all unselected positions.

**Ordered weights.** `regroup_sum` reindexes an arbitrary weight in an
additive commutative monoid. In `weighted` the weight is a product in
original visit order followed by a grouping-dependent factor.
Distribute on the left after reindexing. The semiring can be
noncommutative. A final factor of one gives a multiplier equal to the
number of compatible groupings. Grouping the product itself would
read B,A,A in order of increasing block maximum in the two-block
example. The [trace test](../../Examples/PartitionVisits.lean) uses
composition of list constructors to distinguish that order from A,B,A.
A count cannot choose which grouping to use later.

**Smooth substitution.** For each partition in the
[mixed formula](https://github.com/VladimirMarko/conaled/issues/1329), use
[RepeatedSensitivity.words](../../Applications/AD/RepeatedSensitivity.lean)
on the multilinear outer derivative. Each block contributes along
a single coordinate injection. [visits_run](../../Applications/AD/PartitionVisits.lean)
regroups this expansion by word, summing over *all* compatible
groupings. Thus equality of coordinates and differentiating one
inner operation several times play different roles. `split_partitions`
uses the older separation theorem to give the exact residual sum lost
by requiring injective block assignments. Individual contributions
can cancel. A vanishing residual for one input does not establish
termwise vanishing.

[Checked controls](../../Examples/PartitionVisits.lean) include the
three distinct pairs (A,A), (B,A), (A,B). Equal fillers 7 conceal the
difference between the two A visits. Fillers 3 and 5 expose it.
The A,B,A word has at least two compatible groupings. For square at
zero, take two unit directions and zero mixed input. The two singleton
blocks give 2 on the sole repeated choice. There is no injection of
two blocks into one coordinate, so the injective sum for this partition
is zero. The whole regrouped evaluation gives 2.

## What to share

The common step is a change of indices **before** summation. It saves
a separate bijection for the weighted and smooth expansions. Structural
clients already have a shorter direct proof for their more restrictive
case. Retain the original frame interface and the original multilinear
expansion for callers that have no substitution to perform. The smooth
comparison requires its own analytic higher chain rule. An equivalence
of finite indices cannot supply differentiability.

[Loregian and Trimble, Differential 2-rigs, §5](https://arxiv.org/pdf/2103.00938#page=15)
give a categorical setting for the Leibniz rule and a chain isomorphism
for species. This helps explain why decomposing one marked input under
substitution works. Applying it here would still require a choice of
tensor, derivation and coherent structure maps. A rule for one marked
input alone leaves the repeated-coordinate test open.

[Kock and Weber, Faà di Bruno for operads and internal algebras](https://arxiv.org/pdf/1609.03276)
derive an incidence formula by retaining groupoids of witnesses before
homotopy cardinality. Our increasing enumerations fix the label order,
and our equivalence concerns sets. It supplies no symmetry factors
for unlabelled objects. Revisit the groupoid formulation if a caller
needs substitution modulo symmetries with stabilizers.
