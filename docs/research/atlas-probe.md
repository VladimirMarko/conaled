# Double probes on a refined action atlas

Choose an action on a sheaf M by a locally constant group on the
smooth open site. Let p from U to M be a cover. The atlas records a
chosen lift to U. Between two lifts keep each group label carrying
one projected point to the other. This distinction survives two
independent infinitesimal directions.

## Construct the new atlas first

[`prolongMap`](../../Applications/Orbifolds/AtlasProbe.lean) applies
the original map at the dual stage. The action there uses the label
pulled up from the parameter. This specifies the new objects and
arrows without an equivalence assumption. By
[`dualParameterSieve_cover`](../../SquareKit/SmoothDualCover.lean)
the sieve on a parameter A whose full dual stages lift a given section
covers A. Apply this to the image sieve of p at the dual stage.
This proves `prolongSurjective`. Iterate once more and use
[local generation](../../SquareKit/SheafActionRefinement.lean)
to obtain an atlas on the twice prolonged action. The argument uses a
theorem of this topology. A right adjoint need not preserve covers in
general.

At a generalized point (d,x), evaluate the selected lift at d.
`read_map` commutes with projection to M and with refinement.
The group label is pulled back along the second projection.
The composite of dual inclusion with evaluation is identity, so
the action relation survives. On the regular torsor the comparison
arrow is identity on elements. Its naturality checks every arrow.
Pasting these isomorphisms gives `doubleSquare` on the two lines.
The parameter square holds strictly. For refinement the object maps
agree by `repeat_read`, the labels agree by pullback, and iterating
the original refinements gives `composite`.

## Recover all torsors

For a refinement r from V to U take the pullback chart of the
twice prolonged action over each atlas. Use the twice prolonged r to
make the [represented bibundle](../../Applications/Orbifolds/AtlasBibundle.lean).
The source cover makes it left principal as well as right principal.
Its tensor transformation agrees by a specified modification with
the completed refinement. Pasting the modification with the
[atlas recovery](../../SquareKit/SheafGroupoidAtlasInvarianceRecovery.lean)
comparison gives `commute`. Identity and composition use the unit
bibundle and balanced tensor isomorphisms.

With both atlases covering, recover the prolonged quotient from
each completed chart and apply the two original quotient probe
equivalences. The resulting `transport` is a natural isomorphism on
principal bundles over every parameter. On any cover of the thick
parameter `onOverlap` compares the two gluings of their canonical
descent data via the recovery arrows. This uses effective descent
of the quotient. The [mixed coefficient comparison](../../Applications/Orbifolds/MixedQuotient.lean)
also handles the coordinate change and local cocycles for an action
on a scalar power.

## Controls and scope

[The disk test](../../Examples/AtlasProbe.lean) deletes two different
levels of a coordinate. The two constant lifts of the origin stay
distinct by evaluation at zero. The identity and quarter turn between
them stay distinct even after both quotient comparisons. An observation
of the orbit alone has no such distinction. The same refinement
instantiates the bibundle comparison. A common refinement supplies a
second step.

Two separate identity-atlas controls use the
[existing mixed examples](../../Examples/MixedQuotient.lean).
An ineffective loop remains distinct from identity under inverse
recovery. The clutching torsor recovered through the atlas still
cannot be represented by a global chart, since the counit would then
give the original family a section.

Use this result for changes of atlas inside one action presentation.
For an arbitrary biprincipal bibundle between unrelated groupoids one
would need to prolong the bibundle actions, compare the balanced
quotient with the tensor after prolongation, and identify both
quotient evaluations. An equivalence of the two existing stacks
alone supplies none of those identifications. General groupoid
realization and higher sheaves remain separate questions.
