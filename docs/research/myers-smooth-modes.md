# Smooth context actions before localization

This is the raw adjunction step of the [two-zone contract](myers-flat-contexts.md)
for [#802](https://github.com/VladimirMarko/conaled/issues/802). Use the full
[open site](../../SquareKit/SmoothOpenTopology.lean) and the existing finite
[De Morgan cubes](../../SquareKit/Internal/Cubical/Dimensions.lean).
At every Lean universe u the crisp contexts B are cubical sets valued in
Type u. The ordinary contexts P are smooth presheaves valued in B.
Both context categories live in Type (u+1). Products index over the
small hom sets of the smooth site. This step uses no size assumption on
a universe classifying families.

## Checked correspondence

In [SmoothModes](../../SquareKit/Internal/Cubical/SmoothModes.lean) the
names of the two geometric morphisms refer to their inverse images.
Each includes an adjunction with the two triangle laws and preservation
of finite limits. Both use the very same Γ by `common_restriction`.

| Required context operation | Maps and laws |
|---|---|
| Move a crisp context into P | `constantMode` gives δ ⊣ Γ. The unit is identity. At X the counit restricts along the unique X → point by `constant_counit`. This uses freeness on zero generators. |
| Take points, retaining all cube degrees | `pointMode` gives Γ ⊣ ∇. Each projection of the unit is restriction along that point by `unit_projection`. The counit is evaluation at the identity. `recoverCodiscrete` supplies its inverse with both composites by uniqueness of endomorphisms of the point. |
| Interpret families over a changed context | For either h use [onSlices](../../SquareKit/Internal/GeometricSlice.lean). The right adjoint pulls the direct image back along the unit. For Γ ⊣ ∇, `displayedPoints` identifies maps into that pullback with maps into the point product over the specified restriction of the base. |
| Substitute a context map σ | [pullbackPost](../../SquareKit/Internal/GeometricMixedChange.lean) compares the left actions. For the right actions [directChange](../../SquareKit/Internal/GeometricDirectChange.lean) conjugates the commuting square of postcomposition with σ and application of the left functor. `directChange_transpose` determines its action on arbitrary transposes. |
| Compare with the existing site point | `codiscreteComparison` identifies ∇ with the skyscraper functor by uniqueness of the right adjoint. `codiscrete_isSheaf` gives ordinary sheaf descent in the category of cubical sets. |

The [controls](../../Examples/SmoothModes.lean) transport a proper
two-member principal cover and an empty cover along the inclusion of
topologies. The proper sieve contains every real point. Over the zero
algebra ∇K is terminal for every K, whereas δ of constant cubical Booleans
fails ordinary descent. A terminal Boolean object would equate the constant
true map and identity, which disagree on false at cube zero.

## Dependent cubical filling for ∇

At a stage U in the opposite site, take a cubical parameter a into A(U).
A term of the [point family](../../SquareKit/Internal/Cubical/SmoothPointFilling.lean)
has, for each p from U to the point in the opposite site, a term of Z
over a followed by A(p). Here Z is an arbitrary cubical family over ΓA.
Pairing with the corresponding base and forming the product gives a map
to ∇(total Z)(U). Its projection is a followed by the unit. Conversely,
project that map at p and take its dependent component.

| Check | Lean result |
|---|---|
| Compare both ways, keeping the entire dependent section | `compareStage`, with projection formula `compareStage_coord` |
| Substitute arbitrary cubical parameters and restrict along arbitrary smooth arrows | `compareStage_reindex` and `compareStage_restrict` |
| Keep the cap, tube and uniformity of the chosen filler, including smooth restriction | `atPointsFilling_lawful` and `fill_restrictPoints` |
| Recover the selected operation over a constant base at the point | `atPointsFilling_injective_at_point` |

The [external product](../../SquareKit/Internal/Cubical/IndexedProduct.lean)
uses an index in Type 0 and fibers in Type u. Repeated or omitted indices
are allowed. Selection commutes with filling because each output component
uses just its own projected box. For a nonempty constant product, fill a
diagonal box and project at any one index to recover the original filler.

The [order-two group example](../../Examples/SmoothPointFilling.lean) reads
the edge of a filled empty box on the De Morgan group nerve. Identity and
the other group element give distinct lawful choices, still distinguished
at the real point. At the zero algebra, the index is empty and the two
lifted operations agree. These are comparisons of chosen fillers before
localization. They do not prove the higher loop control for Flat.

## A patch on coherent descent data

Use [CRS Definition 17 and §5.5](https://doi.org/10.1017/S0960129521000359)
with whole smooth stages and ordinary covering sieves. In
[SmoothDescent](../../SquareKit/Internal/Cubical/SmoothDescent.lean)
the initial arrow f belongs to S. The remaining arrows run between the
vertices of a nonempty `Chain`, one interval weight per vertex. Every
subsequent arrow is admissible because pulling S back along f gives the
maximal sieve. Weights are actual De Morgan expressions modulo the cube
equations. Some weight must equal one. Substitution may make an additional
weight zero.

`Descent.get` tests every cube substitution into the parameter cube.
`natural` compares further cube substitutions. The three cases of
`Chain.Omit` implement the zero equations. Removing the first vertex
changes f. Removing an interior vertex composes two arrows. Removing
the last vertex restricts the shorter value to the final stage.
`Omit.valid` and `Omit.path_eq` preserve the weight condition and the
composite with its two residual arrows. The indices, weights and arrows
live in Type 0. For values in Type u the descent data stay in Type u.

For ∇K the [patch](../../SquareKit/Internal/Cubical/SmoothPointPatch.lean)
takes the singleton component of weight one at each point, then evaluates
at its identity. The equations below are equalities of cubical maps.

| Obligation | Lean evidence |
|---|---|
| Unit and patch under arbitrary smooth restriction | `eta_restrict`, `patch_restrict` |
| Maps of input cubical sets, including projections | `eta_post`, `patch_post` |
| Recover the input after gluing its canonical datum | `eta_patch` |
| Preserve a fixed base and recover the whole lift | `patch_over`, `leftInverse_patchOver_liftOver` |

The [examples](../../Examples/SmoothPointPatch.lean) check the proper
line cover, empty cover, interior and final zero weights. The last check
`section_recovery` uses the previous point-family comparison and returns
the actual dependent term. These laws give a strict left inverse.

## The opposite comparison on point products

For a descent datum d, compare d with the canonical datum of its patch.
At any weighted chain and any point q of its last stage, append q,
give that vertex weight t and replace every old weight r by r ∧ s.
Evaluate the result at the identity point. Either s or t must be one.
This keeps a unit weight throughout the construction.

The [chain extension](../../SquareKit/Internal/Cubical/SmoothChainExtension.lean)
preserves substitution and zero equations. In particular deleting the old
last vertex now composes the last arrow with q. The
[cubical deformation](../../SquareKit/Internal/Cubical/SmoothPointDeformation.lean)
uses two interval maps. For the first, fix s at one and vary t from zero
to one. Deleting the added vertex at zero recovers d by the last zero
equation. For the second, fix t at one and vary s from zero to one. At
zero, repeatedly deleting the old vertices reduces to sampling the
composite point. Each suffix is admissible because the appended vertex
has weight one. At one the two interval maps agree.

`leg_start`, `leg_finish` and `leg_joint` check these endpoints.
`leg_fixed` fixes canonical data along both maps. `leg_restrict`,
`leg_post` and `leg_over` prove smooth naturality, compatibility with
maps of cubical sets and the relative equation at every parameter.
The examples check the common endpoint on a proper sieve and the equation
for a family projection. These two paths have a common endpoint. To get
a path from the identity to the reassembled data, reverse the second
path and concatenate. That requires filling in the target. The two
individual paths use no fibrancy hypothesis.

## Filling the descent object

Given a cubical set B with a chosen lawful filler over the terminal
context, [`dataFilling`](../../SquareKit/Internal/Cubical/SmoothDescentFilling.lean)
fills the entire cubical set of descent data for ∇B. It works for every
sieve, even before assuming coverage.

A weighted chain at cube I can acquire new zero weights under substitution.
Thus a projection at I alone would give too little information to feed
the box to the filler on B. [`Observation.At`](../../SquareKit/Internal/Cubical/RepresentedObservation.lean)
keeps the projection over the representable at I. For each real point of
the last stage, `probe` evaluates at every further substitution.
Deleting a zero vertex gives equal projections before filling. This
ensures equal outputs even when the chosen filler is sensitive to its inputs.

`dataFilling_lawful` proves the base and tube equations and uniformity in
the cubical parameter. `assemble_along` also commutes with smooth restriction
and sieve refinement. `joint_filling` uses both possible choices on the
group nerve on the proper joint cover. This establishes filling for closed
B. With coverage, `reassembly` uses the native path concatenation and
reversal operations to give a single path from the identity to patch
followed by η. Dependent filling over a specified base and smooth
naturality of this composite path remain separate obligations.

## Indexed trees before filling

For a map π from A to W of ordinary contexts at level u, the
[raw trees](../../SquareKit/Internal/Cubical/SmoothRawTree.lean)
have labels in the total presheaf A. The
[good trees](../../SquareKit/Internal/Cubical/SmoothIndexedTree.lean)
over w require those labels to lie over the appropriate restrictions
of w. This adapts [CRS Appendix B](https://doi.org/10.1017/S0960129521000359)
from natural numbers to labels in a displayed map. It keeps the matching
equations in the total space, so the last zero deletion can compare
the values reached by different composites without transporting every
branch constructor.

`Good.composes` and `Good.act` prove composition of mixed restrictions
and closure under restriction. This gives the presheaf `trees π`,
its map to W and a leaf inclusion over W. For a covering sieve S,
`patch` takes coherent descent data over the unit of w. Pullback
precomposes the initial arrow of every branch. The path `inverse`
runs from patch of the descent unit to the input tree over that same w.
When an interior weight becomes zero, raw restriction builds a patch
using the original child along each composite. The child's composition
law identifies that patch with the unit construction on the restricted
child. `inverse_restrict` checks every smooth arrow and cube substitution.

The [controls](../../Examples/SmoothIndexedTree.lean) separate three
requirements. An empty patch lies over either Boolean parameter, so
the total object must remember w. A tube that reads the dimension
after its face becomes total breaks raw composition. Finally, collapsing
the generic weight to zero on the proper joint cover gives the indexed
reassembly at the vertex.

## Changing the base and bounding the fibers

[Relabeling](../../SquareKit/Internal/Cubical/SmoothTreeLabels.lean)
preserves the shape of every tree, including the face and the weight
that control boundary reductions. For a map of presheaves, relabeling
commutes with mixed restriction. A commuting square of displayed maps
therefore induces [a map of total tree presheaves](../../SquareKit/Internal/Cubical/SmoothTreeChange.lean).
`mapTrees_id` and `mapTrees_comp` give strict functoriality. The map
preserves leaves, patch of the descent unit and the inverse path.

`mapTrees_pullback` proves that a pullback square gives another pullback
square. Given an output tree and a specified lift of its base parameter,
lift each child over the restriction of that parameter. The lifts satisfy
matching because projection is injective on each fixed fiber. This gives
the comparison to trees rebuilt after substitution. In particular,
`collapse_empty` sends the two empty patches to the same output while
their distinct base values determine the two different lifts.

The [size proofs](../../SquareKit/Internal/Cubical/SmoothTreeSize.lean)
allow independent levels u for the ambient presheaves and v for the
strict fibers. They establish two bounds.

* If π has v-small fibers, `SmallFibers.trees` gives v-small fibers for
  the tree projection. At a fixed w and target stage, reachable labels
  form an image of the sum of the small input fibers over all pairs of
  arrows from the root. Encode them in a small type. Unreachable labels
  receive a dummy code. Relabeling is injective on good trees over w.
  This encoding witnesses size only. The example uses v = 0 with an
  arbitrary ambient level.
* If the horizontal maps of the input square have v-small fibers,
  `SmallFibers.mapTrees` bounds the fibers of the induced map. In a
  fixed output tree, the constructor is already determined. All choices
  of input branches form a small product by induction, and matching
  further restricts those choices. Over a fixed base use the identity
  as the bottom map.

Neither bound selects a decoder or a filling on the relabeled map.
Filling the tree projection uses additional structure on the input,
as described below.

## Transport and composition over moving parameters

Use [mixed restrictions](../../SquareKit/Internal/Cubical/SmoothAction.lean)
on elements of the same smooth cubical presheaves. A
[box](../../SquareKit/Internal/Cubical/SmoothComposition.lean) for π
over a parameter presheaf P consists of a line in the base, a face
in the CCHM face lattice, a cap at zero and a compatible tube on
that face. The parameter can vary in both directions. A lawful
composition takes the box to a section over the far end. It agrees
with the tube there and commutes with every change of P.

The following implements the decomposition in
[Coquand, Huber and Mörtberg, Definition 3 and Lemmas 4–5](https://arxiv.org/pdf/1802.01170#page=4).

1. On a line fixed on a given face, use the constant tube to transport
   along the original projection. To [transport a tree](../../SquareKit/Internal/Cubical/SmoothTreeTransport.lean),
   pull the labels back along the initial endpoint. Transport the generic
   label there. The [induced map](../../SquareKit/Internal/Cubical/SmoothTreeDisplay.lean)
   lifts the input tree uniquely over the parameter before relabeling.
   On a full face the label map is projection, so the output is the
   original tree. Uniformity gives this equation after any substitution.
2. For [homogeneous composition](../../SquareKit/Internal/Cubical/SmoothTreeHcomp.lean)
   use the tree constructor unless the face is total. In that case
   return the supplied top. Tube compatibility and restriction of
   the cap prove the mixed naturality equation across both cases.
3. For [dependent composition](../../SquareKit/Internal/Cubical/SmoothTreeCompose.lean)
   push each side value at r along the line reparameterized by s ↦ r ∨ s,
   using the face r = 1. At zero this transports the cap. At one it fixes
   the tube top. Compose the resulting homogeneous box at the far end.

`Transport.composeTrees_lawful` uses only transport on trees. The
specialization below first derives it from the input composition.
`Composition.onTrees_lawful` requires a chosen lawful composition
on the label projection. Over the terminal base,
`closedComposition_lawful` needs no composition on labels because
transport can keep the input. The example `moving_boundary` uses the
represented interval itself as a moving base. A proper face becomes
total at the zero vertex and the result there is the prescribed leaf
at one.

## Whole fillers and native stages

To [fill at r](../../SquareKit/Internal/Cubical/SmoothFilling.lean),
compose along the line cut off by r ∧ s. Add the face r = 0,
where the tube is the original cap. If a substitution introduces
a new side on this face, the original bottom equation identifies the
two answers. The full line is natural under any parameter substitution.
It follows the base, starts at the cap and agrees with the tube.
At r = 1 the extra face is empty, so `Composition.fill_finish`
recovers exactly the supplied composition.

For [native filling at X](../../SquareKit/Internal/Cubical/SmoothToNative.lean),
extend a cubical parameter Γ to the smooth presheaf with values at Y
given by pairs (f, γ) with f from X to Y in the opposite site and
γ in Γ. Extend the base line, cap and tube by restriction along f.
Fill once and read back at the identity of X. `StageBox.native_lawful`
checks the original cubical `Filling` laws. `StageBox.native_along`
also checks preservation of the chosen operation by smooth restriction.

In the [other direction](../../SquareKit/Internal/Cubical/SmoothFromNative.lean),
`StageFilling` requires this smooth compatibility in addition to each
native law. Read the far endpoint at every stage to construct smooth
composition. The recovery claims differ by direction.

* `Composition.recover` recovers the entire original composition
  operation after passing through native stage fillings.
* `StageFilling.recover_comp` starts from the stage fillings and recovers
  every native far endpoint. It makes no equality claim for independently
  chosen interiors of fillers.

`StageFilling.constant` keeps a single native choice for the smooth
constant presheaf. `distinct_at_empty` reads the two different choices
on the group nerve even at the zero algebra. This differs from the
empty product in the right adjoint. `StageFilling.onTrees` obtains
lawful native fillers on the indexed tree projection at all stages.
The examples also recover composition on the moving interval box.

## Remaining obligations

The comparison for each σ still needs explicit identity and composition
coherence across mode words. Assemble the stage comparisons into the global
displayed interpretation and check the other mode actions. Check the mixed
infinitesimal arrow and scalar client there. Ordinary sheaf descent alone
cannot discharge coherent sieve descent. Dependent elimination for the indexed local replacement,
generic small families, universe lifts, uniform Flat–Path equivalence
and higher control in the contract remain open. No source interpretation
or Agda result follows from this step.

Reproduce the focused check with `direnv exec . lake build Examples.SmoothIndexedTree Examples.SmoothPointPatch Examples.SmoothPointFilling Examples.SmoothModes`
using Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
Run `direnv exec . python3 scripts/check-candidate.py SHA` for the
integrated build and exhaustive audit at the candidate commit.
