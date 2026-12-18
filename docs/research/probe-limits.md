# Limits and local presentations over smooth probes

Two comparisons from [the derivative programme](derivatives-programme.md)
can be stated directly in categories of sheaves. Throughout, D is the
infinitesimal line of the smooth open site. Write T for exponentiation
by D and use two copies for the bundle comparison.

## Which limits does the tangent functor preserve?

[Garner, Definition 1](https://arxiv.org/pdf/1704.08386#page=3)
requires the finite powers over the projection and a specified equalizer.
[ProbeLimits](../../Applications/Orbifolds/ProbeLimits.lean) tests a map
A → B by mapping Dⁿ × A and Dⁿ × B into every presented target for
each n, including zero. Keep the map as a test when all those restriction
maps are bijections. Admit a target if it gives bijections on the same
tests at every depth.

Every presented target qualifies. Currying absorbs another D. For a
limit of admitted targets, extend every component of a cone along the
test. Uniqueness at each vertex makes those extensions compatible.
This proves closure under small limits. The inclusion creates limits,
and the adjunction with D × (–) implies preservation by every tangent
power inside the full subcategory. For example we may take the vertical
equalizer of the tangent of a triple fibre power over an open chart.

For every smooth-site sheaf, the equalizer of T(p) and the stationary
path at the base is also the pullback of T(p) along the zero section.
The base component is forced by projection. This agrees with the ordinary
[pullback test of Cockett and Cruttwell](https://cahierstgdc.com/wp-content/uploads/2018/01/CockettCruttwell-LIX-1.pdf#page=10).
A homotopy equalizer would require a separate proof. Even the homotopy
equalizer of two identity maps on a one-object groupoid has objects
labelled by group elements and arrows given by conjugation.

For a presented target, maps into the actual binary fibre product
correspond bijectively to the pairs of [vertical families](vertical-families.md).
The comparison sends each such pair to the already checked enlarged-stage
sum. Its bijectivity against every parameter gives an isomorphism of
sheaves. Preservation extends this cone to each iterate. Closure alone
does not identify the chosen assembly on every admitted target.

## What is local on the original base?

Let G be an arbitrary ordinary sheaf groupoid and P a principal G-bundle
on D × D × X. [ThickBundles](../../Applications/Orbifolds/ThickBundles.lean)
pulls back T² of the bundle projection along the transpose of the
identity on D × D × X. Call the resulting sheaf C. Its sections over
Y → X are exactly lifts of D × D × Y to P. The smooth-site
[cover theorem](prolong-tensor.md) and pullback stability make C → X
locally surjective. Evaluation supplies a tautological lift over
D × D × C. Pulling the ordinary local trivialization along it exhibits
a regular bundle there.

The [clutching test](../../Examples/ProbeLimits.lean) pulls the opposite
atlas bundle back along the projection from D × D × X. A section of
C → X would evaluate at zero to a section splitting the original torsor.
This rules out a global choice even though the local comparison applies.

Between two regular frames, conjugate a bundle map by their
trivializations and apply full faithfulness of the regular functor.
The resulting arrow respects composition and restriction. Transpose
it to a label in T² of the arrow sheaf. Labels detect equality on a
cover because the product with the two lines preserves epimorphisms
and equality of total maps can be checked after pullback to that cover.

Consequently the regular functor at the enlarged parameter is fully
faithful and locally generating on the original base. The
[universal property](../../SquareKit/StackificationUniversal.lean)
gives an equivalence on transformations and modifications into any
target stack. This step leaves effectiveness of descent for the enlarged
parameter and comparison with the concrete prolonged groupoid to check.
