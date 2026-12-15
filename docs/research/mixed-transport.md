# What the two axes remember about an arrow

Consider a group acting on a finite real coordinate space by smooth
maps. At a fixed label g, apply its coordinate functions to

    x + εu + ηv + εηw.

The four resulting tuples transform together. The mixed tuple is

    Dg(x)w + D²g(x)[u,v].

Here g also denotes its coordinate map. The [mixed evaluation
theorem](weil-prolongation.md#smooth-composition) identifies each
real output component with twice tangent AD. Smooth substitution
proves the group laws over every smooth presentation.

## Coefficients with parameters

[MixedTransport](../../Applications/Orbifolds/MixedTransport.lean)
uses four tuples of sections of the smooth scalar sheaf. A change
of parameter acts on all four tuples. Applying a smooth homomorphism
to both parts of a dual number preserves smooth evaluation by the
coordinate formula for the differential. Applying that observation
twice proves naturality of the action. The group can be infinite
here. Only the example needs a particular finite group.

The two axes are (x,u) and (x,v). Their common base is x. Theorem
`square` checks the pullback on coefficient sheaves. The mixed slot
can vary freely over a given pair. To transport an axis, extend it
to four tuples, act, and restrict. The first three outputs depend
only on the first three inputs, and each axis only on its own pair.
The auxiliary repeated coordinates used to make these extensions
need satisfy no equivariance condition.

## Gluing changes of representatives

[Sheafifying labels](../../SquareKit/SmoothConstantAction.lean)
extends the action to locally constant families of labels. To see
that forgetting w still commutes with the action, restrict to the
covering sieve on which the label comes from a constant. There the
fixed-label identity applies. Separatedness gives the equality on
the original stage.

For two global representatives x and y, the [regular torsor
convention](../../SquareKit/SheafActionQuotient.lean) sends an arrow
from x to y to a label l satisfying x = l·y. Theorem `compatible`
identifies a change between pairs of axes with a single label
satisfying both axis equations. Equality of the two base points
alone would allow unrelated stabilizers on each axis.

For a locally surjective split display, `changes` uses [effective
arrow descent](../../SquareKit/SheafActionQuotientDescent.lean) for
the canonical data of the two charts. A compatible local change
determines a unique global label with the required action. Every
such label gives a compatible change. Restriction of the glued
arrow keeps exactly that label, by `restrictChange_label`.

Run `lake build Examples.MixedTransport`. The [example](../../Examples/MixedTransport.lean)
uses two factors of order two. The first acts by (x,y) ↦ (−x,x²−y)
and the second acts trivially. At the origin both directions are
(1,0) and w is (0,3). The mixed output in y is −3 + 2 = −1.
An ineffective loop and the identity act alike on every tuple.
They give distinct arrows on the universal representative, even
after descent and restriction to the axes.

## Represented families

Over a principal Euclidean open U, [the formal chart](weil-tensor.md)
uses a smooth coproduct. The coefficient action above instead applies
the smooth dual extension twice to the algebra A of functions on U.
[MixedFamilies](../../Applications/Orbifolds/MixedFamilies.lean) compares
these descriptions by smooth inverse maps.

A smooth map out of the double extension is determined by its
restriction to A and its values on the two generators. To extend
compatible data, lift the map on A twice, using the specified
square-zero images. Commutativity suffices. The images need not
annihilate one another. The two lifts recover the original map on the
independent probe since they recover the generators and the real
scalars. This gives the coproduct property against arbitrary smooth
targets. Applying uniqueness on each side proves the inverse laws.

For each represented line this gives four functions on U. Smooth
substitution acts on the double extension, so the functions transform
by precisely the four coefficient action for each fixed label.
Precomposing with a change of open pulls back all four functions.
This compares base change with the probe held fixed. An arbitrary
mixed substitution can also displace the parameter.

Run `lake build Examples.MixedFamilies`. The [checks](../../Examples/MixedFamilies.lean)
read back the product of the generators as mixed coefficient one and
restrict an arbitrary mixed input along a principal inclusion. Opening
`Orbifolds.MixedFamilies` selects the scoped ring, scalar and smooth
instances for the double extension to keep instance search local.

## Torsors on two infinitesimal lines

Write D for the infinitesimal line on the smooth open site. Let M be a
finite power of the scalar sheaf and H the sheafification of a constant
group acting by smooth coordinate maps. Write C for the four tuples
with their mixed action. For every sheaf parameter X,
[quotientEquivalence](../../Applications/Orbifolds/MixedQuotient.lean)
gives an equivalence of groupoids

    [C/H] (X) ≃ [M/H] (D × (D × X)).

An object on either side is a locally trivial H-torsor with an
equivariant map to the indicated target. The forward functor commutes
with arbitrary changes of X. It pulls back the torsor and its arrows
along the projection and evaluates the coefficient family at the two
infinitesimals. In particular a change of trivialization on an overlap
uses its original label. To see why fixed labels suffice for the
coordinate computation, restrict along the covering sieve on which a
locally constant label is represented by constants. Separatedness of
the coefficient sheaf gives the equality before restriction.

The [one-direction argument](../../SquareKit/SmoothQuotientProbe.lean)
works for any target sheaf with an action of H. Sections of the
[dual-stage sheaf](../../SquareKit/SmoothDualSheaf.lean) are maps
out of D with parameters. The
[torsor equivalence](../../SquareKit/SmoothTorsorParameters.lean)
identifies a torsor on D × X with the pullback of its restriction at
zero. Read its equivariant map at the universal epsilon on the total
sheaf of this restricted torsor. Substitution of any square-zero
section recovers the given map. Conversely evaluating a coefficient
family at the universal epsilon recovers its value. Thus an arrow of
pulled-back torsors preserves the evaluated maps precisely when its
unique lift preserves the original coefficient maps.

For a split display, `onCocycles` evaluates the local family and
pulls the actual transition maps back to the thickened display. When
the display is locally surjective, `gluing` identifies the two orders
of gluing and evaluation by a natural isomorphism on compatible maps.
The [display presentation](../../SquareKit/SheafActionQuotientDescentDisplay.lean)
also presents an arbitrary locally surjective sheaf map by its fibers.
The example enables `Action.projectCover` locally to supply the cover
proof for the pulled-back display.

Run `lake build Examples.MixedQuotient`. The
[checks](../../Examples/MixedQuotient.lean) use a quarter-turn clutching
torsor for a trivial C₄ action. Its mixed coefficient is one. A section
after thickening would restrict at both zeros to a forbidden section
on the base. The nonlinear example above still distinguishes the
ineffective loop from the identity after evaluation.

## Boundary of the comparison

This proves the comparison on the groupoids of the action quotient
for this particular probe. It leaves the higher sheaf adjunctions and
presentation independence in [#888](https://github.com/VladimirMarko/conaled/issues/888)
open. The [reduced Myers programme](../history/myers/bridge.md) also
requires general proper étale groupoids. No properness hypothesis is
needed for the torsor calculation here.
