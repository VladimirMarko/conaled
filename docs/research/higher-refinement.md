# Changing a finite higher presentation

On the [finite overlap site](finite-higher-completion.md), a map of
normalized diagrams can fail to be invertible on an open even though
it has a strict inverse on each singleton. What survives after completion?

## A local hypothesis with two consequences

[`LocalInverse`](../../SquareKit/FiniteOverlap/Refinement.lean)
requires inverse pseudofunctors at singleton opens, with both composites
equal to the identities. They need no compatible global choice on larger
opens. The given forward map retains the full indexed coherence data.
This assumption is stronger than a local biequivalence. The construction
uses the small bicategories and normalized restrictions of the
[finite model](../../SquareKit/FiniteOverlap/Diagrams.lean).

First, the completed map acts on a finite family by the corresponding
singleton map at each coordinate. Compose this with the family built from
the local inverses. Projection of the composite at a member of the open
cancels the two singleton pseudofunctors, including their compositors.
Reassembly gives strict inverse laws on each open. This argument also
works on the empty product. For the two maps of completed diagrams the
result is equivalence with the identity maps. Here we use recovery from
singleton data into an effective target, since equality on components
alone would miss the coherence of the indexed maps.

Second, precomposition by the original presentation map is a
biequivalence of mapping bicategories into any effective diagram.
The [descent criterion](../../SquareKit/FiniteOverlap/Effectivity.lean)
supplies effectivity from descent on all covering sieves. On each hom
category the restriction to singletons detects the equivalence. There
we can undo precomposition on strong transformations and modifications
using the local inverses. For a map out of the old presentation, first
complete the new source, apply the family of local inverse maps followed
by the given singleton maps, then use the inverse completion of the
target. The two recoveries are equivalences of indexed maps. Composing
two presentation changes uses their singleton inverses in reverse order.

## Separating examples

[The tests](../../Examples/HigherRefinement.lean) start with the
[four-point diagram](../../Examples/FiniteOverlap.lean) whose overlap
comparison has a nonidentity coefficient. It fails descent before
completion. Its completion is effective. The unit has strict inverses
on the singleton opens by evaluation. The next change is the map
induced by the unit on completed families. The composite still has the
mapping property, and the reverse family carries a marked modification
to a nonidentity modification which we recover by taking its preimage.
A locally discrete target would identify these two parallel cells.

For the weak and zero compositors, project the refined family on any
nonempty open at a chosen point, evaluate the singleton and precompose
with the diagonal. The resulting pseudofunctor is the original one.
A strong transformation between the refined examples would therefore
give the forbidden original transformation. In the locally discrete
control, all parallel two-cells agree but a nonidentity arrow of the
one-object group survives. This is a test of a particular locally
discrete input. The general comparison with ordinary groupoid
completion remains [#745](https://github.com/VladimirMarko/conaled/issues/745).

Nothing here constructs an inverse from a general higher bibundle or
replaces the singleton hypothesis on a site without enough such opens.
General higher Morita invariance and hyperdescent remain open.

## Comparing the routes

For P followed by Q, `successive` compares the hom functors for successive
and composite precomposition on every open. The only change of base
reassociates the two endpoint pseudofunctors. Thus transformations and
modifications agree after that change. The example `marked_routes`
applies this equality to the marked cell. For the completion unit,
`unit_square` compares the two precomposition pseudofunctors after
singleton evaluation, including their coherence maps. On effective
targets `atom_local` makes these coordinates jointly faithful on
modifications. The object comparisons `consecutive` and
`unitComparison` use `recover` to obtain equivalences of indexed maps.
These statements leave coherence between arbitrary systems of such
equivalences open.

The overlap and refinement tests use the finite site of #805 and #835.
The normalization boundary of #744 still matters for unrestricted
coherent data. A geometric application would also need representable
atlas pullbacks, local sections in the chosen coverage and comparison
of the resulting refinements with the descent diagrams. Properness
and étaleness would require separate proofs for an orbifold application.
