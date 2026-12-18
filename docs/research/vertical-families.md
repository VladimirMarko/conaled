# Which families does the vertical lift classify?

[Study #1447](https://github.com/VladimirMarko/conaled/issues/1447).
Write a double tangent as x + d u + e v + de w, with d the inner
variable. The projection T(p) leaves x + e v. The equalizer in
[Garner, Definition 1(vii)](https://arxiv.org/pdf/1704.08386#page=3)
therefore requires v = 0. It imposes **no condition on u**. The
lift alone, which sets both u and v to zero, misses most of the
equalizer. The universal map takes the ordered pair (w,u) based at x
to x + d u + de w.

## Construct the map before taking its inverse

For a smooth algebra A describing the target and a smooth test
algebra R, an arc is a smooth homomorphism A → R[d]/d². Fix a point
x and consider arcs over it. [The construction](../../Applications/Orbifolds/VerticalFamilies.lean)
makes addition on this fibre by adding velocities. Linearity of the
first differential proves preservation of every smooth operation,
even when A has relations.

For n directions use R extended by a square-zero ideal of n-tuples.
Every product of two ideal elements vanishes. The action of a smooth
operation on each column is its first differential at the common
base. This defines a smooth algebra, including for n = 0.
`planeMaps` reads a homomorphism into that algebra in coordinates.
`fiberPower` identifies the maps over x with n arcs over x, naturally
under changes of R by `fiber_natural`. Restricting a pair along the
diagonal adds its columns by `add_map`. This is the glued probe
calculation in algebras. It does not presume a pushout of sheaves.

`assemble` uses the [previous lift and flip](probe-composition.md).
At stage B the site first adjoins e and then d. Evaluating T(p)
uses dualZero at the enlarged stage, killing d. Evaluating p at TM
instead kills e. Thus the raw dual tower stores (x,v,u,w).
`decode` flips it to (x,u,v,w). Theorems `tangent_projection` and
`outer_projection` check these two projections separately.
`distinguishes` takes u = 1 and w = 0, where interchanging the
projections would reject a vertical family.

In raw order the lifted first vector contributes x + de w and
the constant path on the second contributes x + d u. Both project
to x over the enlarged stage. Their ordinary fibre sum at that
stage computes T(m) on this input. `stageSum` performs this addition
and `assemble` puts the result into tangent order. To invert it read the ordinary foot
and the mixed coefficient. The delicate step is showing that x + d w
again preserves every smooth operation. In the differentiated sum
the term containing the variation of each partial derivative is
multiplied by the vanishing column v. The other terms give precisely
the differential on w. This is the proof in `mixed` and `extract`.
`classify` proves both inverses.

## Parameters and iteration

Take an ordinary sheaf X on the smooth open site. A family assigns
a pair to each section of X at each presentation stage and commutes
with every stage change. `represented` identifies natural double
coefficient data with actual maps out of X into the twice prolonged
representable. It uses both directions of the dual presentation
comparison. Any presented target is allowed. The [open client](../../Examples/VerticalFamilies.lean)
uses a principal localization. Only the common point needs to meet
the open condition.

For a vertical family, choose the inverse pair at each section.
Its naturality follows by uniqueness and naturality of assembly.
`unique_family` gives the unique factorization, and `pull_factor`
checks parameter restriction.
The [iteration comparison](../../Applications/Orbifolds/TangentIteration.lean)
checks the actual sheaf equation in both directions by `read_vertical`.
`raw_assembly` identifies the section returned by the inverse comparison
with the enlarged-stage sum above.

There are two iteration tests. First `iterated` enlarges X by n
copies of D. To test the diagram for the target TⁿM itself,
`moveOne` and `moveTwo` curry the extra directions and move them
past one or both distinguished variables. `skip` performs the
permutation by adjacent swaps. `moveTwo_tp`, `moveTwo_pt`, `moveOne_zero` and
`moveOne_still` check the two projections, the base and the constant
path. Consequently `moveTwo_vertical` reflects as well as preserves
the equation. Use pairs on Dⁿ × X as the transported fibre data.
Apply the enlarged-stage sum there and undo the permutation.
`lands` and `target` show this gives exactly one factorization
for every vertical map X → T²(TⁿM). `open_iterate` specializes it
to an open chart. Limit preservation by exponentiation alone
would leave the identification of the equalizer open.

## Decision for #743

The [scalar test](../../Examples/VerticalFamilies.lean) keeps u arbitrary
and distinguishes w = 0 from w = 1. The projection to square-zero
axes identifies these two answers. Use the independent product for
vertical classification and the glued probe for fibre powers.

Reuse the fibre monoid laws, change of coefficients, lift addition,
coassociativity and lift exchange together with the earlier flip
involution, braid and fixed lift. These are coefficient and family
laws. A bundled tangent category still needs a single ambient category
closed under the designated fibre objects, its chosen limit cones
and comparison maps, and the natural bundle diagrams there, including
functoriality of the chosen addition on all bundle objects. We have not shown that arbitrary smooth sheaves satisfy
these comparisons or that the construction descends to quotient stacks.
