# Evaluating indexed trees and recovering points

This is a step in [#802](https://github.com/VladimirMarko/conaled/issues/802)
after [composition and filling](myers-smooth-modes.md#whole-fillers-and-native-stages).
The model contract is [the two-zone construction](myers-flat-contexts.md).
All the following statements are about raw smooth cubical presheaves.

## How matching survives evaluation

Fix a map π from A to W at level u. A tree over w can have no leaves.
The target [algebra](../../SquareKit/Internal/Cubical/SmoothTreeAlgebra.lean)
therefore takes w explicitly when assembling a patch. It works over a
projection from a presheaf M at an independent level v to W. The input
includes the branch on A, operations for coherent patch data and the
inverse path, and a homogeneous composition operation on proper faces.
The equations prescribe both endpoints of the inverse path, the result
when a tube becomes total, and the action of mixed restrictions.

A direct recursive call on each branch would leave a matching obligation
before the patch operation could consume the results. Instead
[Eval](../../SquareKit/Internal/Cubical/SmoothTreeEvaluation.lean)
relates a base, a raw tree and a proposed result. First prove uniqueness
by induction on a derivation. Next prove stability of derivations under
restriction. When an inverse weight specializes to zero, the recursive
derivation restricted along each composite supplies the children of the
unit datum. When a face becomes total, take the derivation on its tube
at one. Finally induct on goodness. Uniqueness applied to the restricted
derivations gives precisely the matching and deletion laws for the
evaluated children. Thus every good tree has a unique result.

The external Lean function uses choice on non-leaves. On a leaf it
reduces to the supplied branch. If a projection to the trees respects
each constructor, the result is a section, by induction on evaluation.
The [self-algebra](../../SquareKit/Internal/Cubical/SmoothTreeFold.lean)
recovers the original tree, even for empty patches.

## A retraction over the original base

The [represented tube](../../SquareKit/Internal/Cubical/SmoothTubeComposition.lean)
uses the free smooth extension of the representable cube. Evaluate the
given composition at its generic element. Uniformity compares a
restriction with the box represented at the new element. This supplies
the algebra’s homogeneous composition. Both the tree constructor and
the restriction of dependent composition to constant lines supply this
operation. `TubeOver.finish_tree` checks recovery of the actual constructor.

For a cubical map p from B to C, [pointwise composition](../../SquareKit/Internal/Cubical/SmoothPointComposition.lean)
on ∇p uses composition on δp. Read the box at the point and evaluate
its entries at the identity. Transpose the result back by Γ ⊣ ∇.
Equality follows by checking every coordinate, including the empty
product. The retraction of the descent unit for ∇ is strict, so a
constant line gives the inverse path in this algebra.

[Point extension](../../SquareKit/Internal/Cubical/SmoothPointExtension.lean)
uses this algebra for any commuting square from Γπ to p. Only a lawful homogeneous
operation on ∇p is needed for this extension. The branch
on ΓA extends to Γ of the trees over the original map from ΓW to C.
The leaf equation and projection equation hold as equalities of
cubical maps. `Points.onPoints_pre` proves naturality under any commuting
square into π with the chosen target operation held fixed. Specialize π to δp and both horizontal maps to identity.

| Contract input | Admitted fragment | Lean result |
|---|---|---|
| Ordinary induction at box | A displayed algebra over π, target level v independent of u | `Algebra.fold_leaf` by reduction, `Algebra.fold_move`, `Algebra.Displays.section_fold` |
| Point extension | Same level u, base map from ΓW, homogeneous operation on ∇p | `Points.onPoints_leaf`, `Points.onPoints_over` |
| First crisp recovery | Same level u, chosen lawful composition on δp, V = Γ(trees δp) | `Points.j_retract` gives B → V → B equal to identity, `Points.retract_over` preserves C |

The [examples](../../Examples/SmoothTreeEvaluation.lean) include the
two-element group nerve for either chosen filler. No claim about
null homotopies of its generator is needed for this one recovery.
The leaf inclusion is monic by constructor injectivity, with no filling
assumption (`Points.j_mono`). The reverse composite on V is handled below.
A motive over the whole tree space needs dependent patch and composition
operations. [Dependent elimination](#dependent-elimination-with-ordinary-patching)
derives these from locality and filling. The [universe constructions](myers-smooth-universes.md)
support [uniform Flat–Path exchange](myers-smooth-universes.md#uniform-crisp-exchange).
Source preservation belongs to #803.

Run `direnv exec . lake build Examples.SmoothTreeEvaluation` and
`direnv exec . python3 scripts/check-candidate.py SHA` at the captured revision.

## Sections given dependent patch data

Let q map M to the trees over π, with A, W and M at level u.
[DependentPatch](../../SquareKit/Internal/Cubical/SmoothDependentPatch.lean)
lifts the patch and inverse path of those trees. It includes no branch,
composition or section. Given a branch above the leaves and lawful
composition on q, `DependentPatch.extend` constructs a section.
`extend_section` proves projection and `extend_leaf` computes by reduction.

The homogeneous operation in the base has to be the actual constructor.
No transport on the original labels is available in these hypotheses.
`HomogeneousOp.fill` cuts the constant line using the same box operation
as for moving lines and applies any lawful homogeneous operation. Here
that operation is the tree constructor. This yields a line from
the cap to that constructor, fixed to the prescribed tube. Compose in
the motive over this line. Uniformity and the equation on a newly full
face give the remaining algebra laws. No uniqueness of compositions is
used. The identity motive checks the section against the original trees.

Two supporting operations keep the chosen filling data.

* [Pullback](../../SquareKit/Internal/Cubical/SmoothPullbackComposition.lean)
  lifts a chosen composition along an arbitrary pullback square. Projection
  and uniqueness of the lift give equality of the operations for the
  identity square and for pasting. The test uses a noninjective base map twice.
* [Reverse filling](../../SquareKit/Internal/Cubical/SmoothBackwards.lean)
  starts at one, reverses the base line and the prescribed tube, then
  reverses the filled line. Projection, both endpoints, the original tube
  and uniformity are checked. The moving interval test specializes a
  proper face to a total one.

## Comparing a patch with its sample

For an arrow f in S, [prepend](../../SquareKit/Internal/Cubical/SmoothChainPrefix.lean)
restricts a descent datum to the domain of f and inserts f as the first
vertex of each chain. Scale the old weights by s and give the new vertex
weight t. Either s or t must be one. At (1,0) delete the first vertex.
At (0,1) delete all later vertices to obtain the unit of the sample at f.
The two legs meet at (1,1), fix canonical data and preserve a specified
base. The result is natural in cube substitutions for fixed f. It applies
to every point of a covered stage.

## Dependent extension at points

Fix a smooth display π from A to W. On applying Γ to its leaf inclusion,
every filled native family Z on Γ(trees π) has the following extension
property at the same level u. A section on ΓA lifts to a section on
Γ(trees π) and restriction along the inclusion recovers the supplied
branch. The proof does not require composition on π.

1. [Patch inputs](../../SquareKit/Internal/Cubical/SmoothPatchInput.lean)
   range over all covering sieves and include the parameter and coherent
   data over it. A cover with an element gives the canonical patch input.
   [Lifting the patch and its inverse](../../SquareKit/Internal/Cubical/SmoothPatchLift.lean)
   on these presheaves supplies the previously required dependent patch.
2. At the point, the identity belongs to every covering sieve. [Sampling
   it](../../SquareKit/Internal/Cubical/SmoothPointContraction.lean) splits
   the canonical input. The two legs above compare the canonical input
   on that sample with the original input. Both are stationary on canonical
   data. This uses no strict assertion that an arbitrary datum is canonical.
3. [Lift the inverse path backwards](../../SquareKit/Internal/Cubical/SmoothPathLift.lean)
   from the supplied value at the sample. Follow the two legs to obtain
   the patch. On canonical inputs those two lifts can move inside the
   starting fiber. [Change the start](../../SquareKit/Internal/Cubical/SmoothPathStart.lean)
   of the lifted inverse path along each, preserving its base and end.
   This supplies the required path without assuming regular transport.
4. [Transpose the line](../../SquareKit/Internal/Cubical/SmoothPointLine.lean)
   along Γ ⊣ ∇ and use the pullback to retain the entire tree. Then
   [point induction](../../SquareKit/Internal/Cubical/SmoothPointInduction.lean)
   gives the lift against any p with lawful composition on δp. Apply this
   to the comprehension projection of Z, transporting the chosen filling
   across the comparison with its actual fibers.

| Judgment | Hypotheses | Checked result |
|---|---|---|
| Section on points | π arbitrary, Z on Γ(trees π), lawful native filling | `Points.extendSection` and `Points.extendSection_leaf` |
| Varying path motive | Same hypotheses, two sections of Z, path between their restrictions | `Points.extend_path` extends the given path with its restriction equation |
| Reverse crisp recovery | p from B to C with lawful composition on δp, retraction q above, j from B to V | `Points.recovery` is a native path over C from j after q to identity on V. `Points.recovery_leaf` restricts it to reflexivity, using the endpoint equality `Points.returned_leaf` and path reindexing. |

The example checks both recoveries on the group nerve for either
chosen filling. External choice selects a section. Its leaf equation
is propositional. This is separate from reduction on leaves of the
algebraic fold. The relative point retraction witnesses the recovery
on V. For [crisp induction](myers-smooth-universes.md#crisp-induction-and-its-computation)
with a varying smooth motive, transpose the point lift directly.

## A loop distinct from reflexivity at points

[The separation example](../../Examples/SmoothTreeSeparation.lean) uses
the De Morgan nerve B(ℤ/2) over the terminal context at level zero.
A native two-path between the loops of the two group elements would
restrict to one on Cartesian cubes. The carrier comparison takes each
restricted loop to the loop built from its group element. Reindexing
to the representable point gives the central homotopy on the trivial
section by the group unit laws. This contradicts
[the fixed-boundary square obstruction](../../Examples/CartesianHigherSeparation.lean).

For the nerve projection p, apply j to the loops. Any two-path between
the results would map back along q. The equation j ≫ q = 𝟙 recovers
both original loops with their endpoints. The unit loop maps to
reflexivity. Thus `boxed_nontrivial` rules out a native two-path from
reflexivity to the other loop in Γ(trees δp). This control concerns
the inclusion at points. It does not identify arbitrary paths of the
reflected family with reflected paths.

## From patching to a comparison on descent inputs

Fix a map p from M to B at level u, with patch operation R and inverse
line ℓ over B. Write η for the unit on covered values. A patch input
contains the sieve, its covering proof, a parameter in B and descent
data over that parameter. On this presheaf the argument of
[CRS Proposition 20](https://doi.org/10.1017/S0960129521000359)
works without choosing any member of a sieve.

For a datum d, apply ℓ to each entry, pulling the cover back along
the entire chain. This gives a line from applying Rη to every entry
to d. To compare that start with η(Rd), evaluate d on the
[join of an outer and an inner chain](../../SquareKit/Internal/Cubical/SmoothChainSplice.lean).
Scale the outer weights by t and the inner weights by s using meet,
with s or t equal to one. The inner sieve at each outer observation
is the pullback along its composite. Deleting the last outer vertex
composes its arrow into the first inner arrow. Thus the resulting
inner datum restricts along that arrow, exactly as required by
naturality of R.

[Apply R to those inner data](../../SquareKit/Internal/Cubical/SmoothPatchSplice.lean).
At (s,t) = (0,1), deleting all inner vertices gives Rη on each
entry. At (1,0), deleting all outer vertices gives η(Rd). Pass
through (1,1). For d = ηm the entire comparison stays at η(Rηm).
Keeping both legs avoids any assumption that composition preserves
a constant line.

| Semantic operation at level u | Checked result |
|---|---|
| Apply the inverse on every entry | `PatchInput.inverse_one` gives the identity endpoint. `mapInverse_unit` gives the entire line on units. |
| Compare the other endpoint with η after patching | [`adjustment` and `adjustment_end`](../../SquareKit/Internal/Cubical/SmoothPatchAdjustment.lean) give both stationary legs, natural under smooth and cube substitutions. |
| Lift over a parameter map sending specified inputs to units | `lift_along_unit` requires lawful composition on the map to the presheaf of patch inputs. It retains the prescribed base line on the specified inputs. |

[Controls](../../Examples/SmoothPatchAdjustment.lean) retain both
Boolean parameters over the empty cover. On the proper joint cover,
the stationary value uses an actual patch, distinct from the original
leaf. The next step supplies composition on the map of descent inputs
induced by a motive.

## Composition on the map of patch inputs

Let q from A to M carry lawful composition and let p from M to W
be arbitrary, at a common level u. Postcomposition with q induces
a map from patch inputs over pq to patch inputs over p. The previous
lift needs composition on this induced map.

1. [Observe a box](../../SquareKit/Internal/Cubical/SmoothPatchObservation.lean)
   along a covered arrow and weighted chain. The sieve stays fixed
   along a line by specializing one fresh cube coordinate. At the
   final smooth stage use the representable probe, so the line, cap
   and tube extend to every further arrow and cube substitution.
2. [Compare the entire boxes](../../SquareKit/Internal/Cubical/SmoothPatchUniformity.lean).
   Under zero deletion the residual arrow on the last stage changes
   the probe. Uniformity of the supplied composition gives exactly
   the restriction along this arrow. Pointwise choices alone would
   give no such equation.
3. [Assemble the endpoints](../../SquareKit/Internal/Cubical/SmoothPatchComposition.lean)
   into a descent datum. Keep the sieve and parameter of the far
   endpoint even when no chain exists. `PatchInput.compose_lawful`
   proves the projection, full-face and arbitrary substitution laws.
   With patching on p, `PatchInput.lift` now gives the adjusted lift
   over the canonical datum. On units it retains the prescribed
   inverse line all the way to the original input.

[Checks](../../Examples/SmoothPatchComposition.lean) specialize final
deletion, fullness after a change of stage and cube, and the parameter
equation for either Boolean at the empty cover. The lifted values
live in the presheaf of patch inputs. The following construction
applies the motive's patch and corrects the endpoint of its inverse.

## Dependent elimination with ordinary patching

Let π from D to W be arbitrary. For r from A to trees π, supply
ordinary patching over r and lawful composition on r. All four
presheaves live at a common level u. The construction now derives
the dependent patch required by the fold.

* On a lifted input mapping to η of a covered tree, [regard the
  branches as descent data for r](../../SquareKit/Internal/Cubical/SmoothPatchRebase.lean)
  and patch them. The new parameter is that very tree. The same
  construction along the lifted line projects to the prescribed
  inverse line in the tree space.
* The resulting line ends at the motive patch of a unit. Its own
  inverse gives a vertical line from there to the required value.
  [Reverse, change the start and reverse again](../../SquareKit/Internal/Cubical/SmoothLocalExtension.lean).
  The entire projection stays fixed and the end is now correct.
  This constructs `patchLift_of_patching` without regularity or a
  chosen member of the cover.

| Judgment | Additional input | Result |
|---|---|---|
| Eliminate on indexed trees | A branch a from D to A over the leaf | `extendLocal` and `extendLocal_section` give a section over all trees. |
| Compute on a leaf | Same branch | `extendLocal_leaf` holds by reflexivity. |

[The example](../../Examples/SmoothLocalExtension.lean) indexes another
tree family by the original trees and extends the double leaf. The
section recovers the underlying tree on the proper joint cover and
for both parameters of the empty patch.

This proves the construction direction needed from CRS Lemma 29
for these motives. External choice selects a dependent patch once
for the fold. No strict comparison of independent choices under
pullback is asserted. The next sections treat [larger motives](#elimination-into-a-larger-motive)
and [paths between sections](#paths-between-sections-of-a-local-family).

## Elimination into a larger motive

For levels u and v, raise presheaves at u to max(u,v) by objectwise
`ULift`. The [tree comparison](../../SquareKit/Internal/Cubical/SmoothTreeRaise.lean)
is an isomorphism from the raised original tree object to the trees
on raised labels. Its inverse lowers the labels. Both actions keep
the parameter and all constructor shapes, including empty patches,
and commute with substitution. Both leaf equations hold by
reflexivity. The proof uses [relabeling](../../SquareKit/Internal/Cubical/SmoothTreeLabels.lean)
and [matching](../../SquareKit/Internal/Cubical/SmoothTreeChange.lean)
across the two levels.

[Pull back patching](../../SquareKit/Internal/Cubical/SmoothPullbackPatch.lean)
along the inverse comparison. In a pullback square, the patch and its
inverse project to the original operations and the specified parameter.
Those two projections determine the output. The chosen composition
pulls back along the same square.

| Semantic operation | Inputs and checked result |
|---|---|
| Larger dependent elimination | Given π at u, a patched motive with lawful composition over the raised trees at max(u,v), and a branch over the raised leaf, [`extendRaised`](../../SquareKit/Internal/Cubical/SmoothRaisedExtension.lean) is a section by `extendRaised_section`. The branch equation `extendRaised_leaf` holds by reflexivity. |
| Lift against an arbitrary patched map with lawful composition | `lift_local` solves each commuting square with the raised leaf on the left. The bottom map need not be the identity. |

[One level higher](../../Examples/SmoothRaisedExtension.lean) the
second tree family still computes on leaves and recovers the original
tree on both covers. This comparison changes the ambient Lean level
explicitly. It supplies neither a universe classifier nor strict
substitution of arbitrary independent choices. Extending paths
between sections uses the local path motive constructed below.

## Paths over a smooth base

For q from A to W and two maps from W to A at level u, a
[vertical path](../../SquareKit/Internal/Cubical/SmoothVerticalPath.lean)
stores a base element and one A value in the cube with a fresh
coordinate. This value lies over the weakened base. Specializing
the fresh coordinate to zero and one must give the supplied ends.
The definition itself does not require those maps to be sections.

| Semantic operation | Checked result |
|---|---|
| Abstract a line over a fixed parameter map, or evaluate a family of paths | `abstractPath_eval` and `eval_abstractPath` recover the entire inputs. `abstractPath_reindex` and `eval_reindex` commute with arbitrary parameter changes. |
| Preserve a fiber bound at level v | `small_fibers` embeds the data at a fixed base into a single q fiber in the extended cube. |
| Compare with native paths when both ends are sections | At each smooth stage, [`nativeIso`](../../SquareKit/Internal/Cubical/SmoothVerticalNative.lean) identifies the actual fibers with homogeneous paths in the native fiber family. The inverse reads the path at the fresh coordinate. `nativeIso_smooth` checks the action of smooth restriction at every generalized element and interval argument. |

[The interval example](../../Examples/SmoothVerticalPath.lean) reads
back every supplied dimension after conversion at an arbitrary smooth
stage. This identifies the path object before choosing composition
or proving patching. It makes no claim of agreement between
independently chosen operations.

## Paths between sections of a local family

Let q have two sections at level u. To compose vertical paths over
a line in the base, impose both endpoint sections as walls in the
underlying box. To patch vertical paths, first patch the observations
at each interval argument. At the endpoints this gives the patch of
unit data. Use the two supplied inverse paths there as walls for
homogeneous composition, so the result has exactly the prescribed ends.

On unit data there is an inverse path at **every** argument. Add the
face s = 1 with this whole inverse as its tube. At s = 0 the extra
face is empty and uniformity gives the previous corrected patch.
At s = 1 the face is full and composition returns the original path.
The two ends stay fixed throughout. This works even when composition
in a constant family changes a constant cap away from the walls.

| Semantic operation | Checked result |
|---|---|
| Fill the vertical path family | [`compose_lawful`](../../SquareKit/Internal/Cubical/SmoothVerticalComposition.lean) uses lawful composition on q, with full-face and parameter-change laws. |
| Patch the same family | [`patching`](../../SquareKit/Internal/Cubical/SmoothVerticalPatch.lean) needs patching and only lawful homogeneous composition on q. The inverse has the two computations `inverse_zero` and `inverse_one`. |
| Extend a path between given sections from leaves to all trees | For a patched motive with lawful composition [`extend_line` and `extend_line_raised`](../../SquareKit/Internal/Cubical/SmoothVerticalExtension.lean) give a line over the identity with those ends. Its restriction is the given line, also for raised leaves into level max(u,v). |

[Decoration of raised trees](../../Examples/SmoothVerticalExtension.lean)
and direct inclusion as a leaf are homotopic over the tree parameter
by a line constant on raised leaves. This checks uniqueness up to a
relative path for this pair of sections. A comparison of entire
mapping objects needs the extension at generic parameters.

## Recovery on section objects

Take π from A to W and a patched motive q with lawful composition over
its trees. Both live at u. Flatten the smooth and cube indices and
pass to families on the category of elements. This gives cartesian
closure of the slice and hence the existing dependent product
adjunction. The [section object](../../SquareKit/Internal/Cubical/SmoothSectionSpace.lean)
represents sections with arbitrary parameters over W. The branch
object uses the same construction with q pulled back to the leaves.
The domain π needs no filling for these raw objects.

| Semantic operation | Checked result |
|---|---|
| Read a family of sections | `SectionSpace.read` is a bijection with maps on the domain pullback satisfying the display equation. `read_along` preserves substitution. `productBaseChange` specializes the dependent product comparison to any pullback. |
| Read a path of sections | [`readTrace`](../../SquareKit/Internal/Cubical/SmoothSectionLine.lean) uses the cylinder pullback isomorphism. `read_endpoint` and `read_forget` preserve endpoint insertion and constant paths. |
| Extend at a parameter | [`parameter_section` and `parameter_line`](../../SquareKit/Internal/Cubical/SmoothParameterExtension.lean) compare any two chosen pullbacks of labels and trees with the trees formed on the new labels. |
| Extend the generic branch and restrict | [`extendSections_restrictSections`](../../SquareKit/Internal/Cubical/SmoothLeafSections.lean) gives the identity on the branch object. |
| Restrict and extend | [`lift_trace`](../../SquareKit/Internal/Cubical/SmoothLeafHomotopy.lean) lifts any branch line between restrictions of specified sections. Apply it to the constant line on the generic restriction. `recoveryTrace_zero` gives the composite, `recoveryTrace_one` the identity and `recoveryTrace_relative` the constant restriction throughout. |

[The second tree family](../../Examples/SmoothLeafSections.lean)
tests the entire restricted line and two substitutions. Both maps
and the homotopy are chosen once in the slice. Reindexing them makes
no comparison with a new independent choice of extension. These
recoveries concern raw section objects. Filling dependent products,
contracting the internal homotopy fibers, and comparing the modal
mapping types across the point adjunction are separate steps.

## Contracting the fibers of restriction

For r from E to B in a slice over W, [`fiberEquiv`](../../SquareKit/Internal/Cubical/SmoothPathFiber.lean)
identifies a generalized element of the homotopy fiber object with
a pair (x,p). Here x is in E and p is a path from r(x) to a variable
y in B. The map `target` returns y. For any section s of r the center
over y is (s(y), constant y).

Take r to be restriction of sections to leaves and s the generic
extension above. Lift p to a path K from x to s(y). At time t keep
K(t) and the remaining path u ↦ p(t ∨ u). Its start is r(K(t))
and its end is still y. At zero this pair recovers (x,p). At one it
gives the center. [`restriction_contraction`](../../SquareKit/Internal/Cubical/SmoothFiberContraction.lean)
proves these laws over the entire fiber object for any patched
motive with lawful composition. The witness equation identifies the
whole path at every t. It does not use regularity of a filler.

[The interval test](../../Examples/SmoothPathFiber.lean) takes the
identity on the cylinder as the input path and reads back t ∨ u,
including at the empty smooth stage. The contraction holds on the
raw objects before a filling operation is chosen for Π. This does
not supply a code for the equivalence in a local universe.

## Operations on dependent products

For a domain f from A to W, a map i from A to B and a family q over
B, the section object is Π along f of the pullback of q along i.
This includes both section objects of the restriction comparison.
At a generalized argument a, read a section by evaluating in the
fiber over i(a). The result is natural in both stage and cube.

| Semantic operation | Checked result |
|---|---|
| Evaluate and bound a dependent product | [`app_ext`](../../SquareKit/Internal/Cubical/SmoothSectionApplication.lean) separates sections by all generalized arguments. `small_fibers` embeds the fiber into a product over restrictions, domain fibers and result fibers. A common bound v on f and q suffices, independently of the ambient level u. |
| Compose functions over a moving base | [`compose_lawful`](../../SquareKit/Internal/Cubical/SmoothSectionComposition.lean) uses lawful composition on f and q. Fill the far argument backwards in f, then evaluate the cap and walls on it and compose in q. The calculation commutes with changes of the parameter. |
| Patch functions | [`patching`](../../SquareKit/Internal/Cubical/SmoothSectionPatch.lean) uses patching only on q. Restrict the argument along each entire weighted chain before evaluating the datum. The supplied inverse in q acts pointwise. `patch_app` computes the result at an arbitrary argument. |

[The example](../../Examples/SmoothSectionOperations.lean) fills both
the branch and section objects when π and the motive have lawful
composition. Over the empty cover it evaluates the patched function
to the tree patch at the original Boolean parameter. Functions and
vertical paths use the same [conversion from natural maps to patch
operations](../../SquareKit/Internal/Cubical/SmoothPatchMaps.lean).
These constructions operate on displays. The [constructor codes](myers-smooth-universes.md#codes-for-dependent-constructors)
classify them and compare the decoded operations.

[Small families on mixed stages](myers-smooth-universes.md) describes
how to encode these displays at a common level.
