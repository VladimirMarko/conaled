# Univalence in the smooth mixed local and filled universes

[Mixed.Decoding.univalence](../../SquareKit/Internal/Cubical/SmoothUnivalence.lean)
and [Mixed.Decoding.filled_univalence](../../SquareKit/Internal/Cubical/SmoothFilledUnivalence.lean)
prove that transport from code paths to internal equivalences has a vertical
inverse for each decoder. Both proofs compare contraction witnesses and
cancel on paths with a moving source.

## Statement and choices

Fix u. Work in mixed presheaves on the smooth presentation site and De Morgan
cubes, with values in Type (u+1). Take **any** such parameter W and two maps
c₀, c₁ to PatchCode.V. The displays t and a are arbitrary pullbacks of
[Decoding.localMap](../../SquareKit/Internal/Cubical/SmoothDecoderComposition.lean)
at those maps. Their fibers are u-small. Each name specifies composition and
patching, including the inverse path on unit data. The decoder recovers
[the selected operations](../../SquareKit/Internal/Cubical/SmoothDecoderRecovery.lean).
There is no smallness or representability assumption on W.

In [SmoothPathToEquiv](../../SquareKit/Internal/Cubical/SmoothPathToEquiv.lean)
take p = localMap and hF = local_lawful. The claim is
`LineTransport.Univalent hF c s q` for every such pair of squares s, q.
It asks for a map over W inverse to `pathToEquiv` with **both** vertical
homotopies. The source is the display of lines in V with these endpoints,
formed by `Vertical.Along` over the terminal object. The target is
[EquivalenceSpace.display t a](../../SquareKit/Internal/Cubical/SmoothEquivSum.lean).
Its elements contain a function and, for every target, a center and a
contraction of its homotopy fiber. These are data in the presheaf. The
equivalence compares underlying displays without requiring a function to
preserve either operation. For local endpoints the target has local operations and u-small fibers
by `localOps` and `small`. The path display can be formed at the ambient
level without assuming that its fibers are u-small.

For the filled version use baseCodes, decoderMap and composition_lawful.
The same forward construction applies. Local composition pulls this one back
along the forgetful square. Dropping patching retains the selected composition.
The filled Glue argument below needs no local operation. The last step of
`local_beta` uses local operations on the equivalence witness display.

## What the maps compute

* [LineTransport.map](../../SquareKit/Internal/Cubical/SmoothLineTransport.lean)
  fills the empty tube on the decoder starting at the generic source element
  and reads its endpoint through the target square. Backward filling and
  comparison of lifts give the two homotopies for **this element transport**.
  Over the generic code path, `package` chooses fiber contractions once.
  `LineTransport.apply` identifies the function represented by the resulting
  internal map at any generalized path, on any endpoint pullbacks.
* In reverse, `read` evaluates the chosen centers for the inverse function and
  right homotopy. Evaluating contraction at the reflexive fiber element gives
  the left homotopy. This forgets the remaining contraction data.
  [common_code_transport](../../SquareKit/Internal/Cubical/SmoothCodePath.lean)
  retains the realigned Glue square. Pull a decoder lift into it and unglue.
  The two boundary equations give a line between the images of the lifted
  endpoints. With the given function at zero and identity at one, this
  compares the given function to transport.
* [PatchCode.lift_line](../../SquareKit/Internal/Cubical/SmoothPatchConnection.lean)
  chooses intermediate patches while retaining the exact local endpoints.
  A local decoder lift projects to a filled lift, so the preceding calculation
  still applies. `local_ua` runs it on the generic internal equivalence.
  This produces one map u over W in the reverse direction, with a vertical
  path between the two represented functions. `functions_path` transposes
  that path, and `local_beta` lifts its reverse through the witness display.

Restriction of the forward function commutes by equality through the
specified squares (`pre`, using uniform filling). Restricting the chosen
internal arrows and paths uses composition and line reindexing. The equations
for two changes follow by associativity and `Vertical.Along.line_pre`.
`restrict` transports the representation through a further pair of squares.
The [scalar test](../../Examples/SmoothUnivalence.lean) checks two substitutions
on the line and both ends of the comparison. There is no asserted equality
between independent choices of realignment, patch lift or contractions after
rebuilding the presentations. The Glue computation itself gives a path.
For the cube-constant scalar sheaf that path forces equality. Transport for
the involution x ↦ 1 − x moves zero, whereas the stationary loop at the very
same local code acts by identity. Hence endpoints alone cannot supply this
calculation. [The tagged-unit control](non-univalent-cubical-universe.md)
separately refutes an inference from lawful filling of codes and decoder.

## Right inverse on complete equivalences

[Witness.comparison](../../SquareKit/Internal/Cubical/SmoothWitnessComparison.lean)
joins any two choices of witness over a common function, uniformly in the
parameter. The proof works one fiber at a time inside the presheaf.

1. Use the first contraction to move its center to the second center.
   Lift this line to a line of contraction data starting at the first witness.
   This gives the desired center, with potentially different contraction paths.
2. In a contractible fiber two paths with common endpoints are homotopic
   relative to those endpoints. Contract both paths to the same center.
   Their endpoints move together. The filling in `parallel` fixes both
   ends while comparing the two paths.
3. Transpose this comparison through the section spaces for contractions
   and for all target elements. Append it to the lifted line. This keeps
   both prescribed witnesses as exact endpoints.

Apply the comparison on the whole equivalence object to the endpoint of
`local_beta` and the identity. Now `right_inverse_of_comparison` supplies
the right homotopy. The [tree example](../../Examples/SmoothUnivalence.lean)
shows why these paths matter. Even for the identity map, a fiber element
with a nonconstant return path forces the contraction to move.

## Left inverse on all code paths

Write F for transport and U for the reverse map. Applying the right
homotopy at F(x) joins F(U(F(x))) to F(x). It remains to show that
a path between F(x) and F(z) gives a path between x and z.

* Allow the source to vary over V × W, holding the target fixed over W.
  Pull the moving endpoint displays back along the section selecting the
  original source. `Witness.transfer` evaluates both versions of transport
  on the same line and the same endpoint squares. The represented functions
  agree by the evaluation law. Evaluate the given homotopy on elements,
  then lift that function homotopy to the chosen moving witnesses.
* Postcompose with the moving reverse map. This produces a vertical path
  between the images of x and z under an endomorphism of the based paths
  preserving the moving source. No inverse law for this endomorphism is needed.
* [Witness.cancel](../../SquareKit/Internal/Cubical/SmoothPathCancellation.lean)
  uses [Based.contraction](../../SquareKit/Internal/Cubical/SmoothBasedPath.lean).
  The contraction sends a path to its successive suffixes. Projecting to
  the moving source recovers the original path. Apply the endomorphism to
  both suffix lines. Their starts are joined vertically and their ends
  agree. Fill to align the starts, then use contractibility of the based
  total over W to compare the lines relative to their endpoints.
  Projecting gives a homotopy of the original code paths fixing both ends.
  This step uses lawful composition on V and the path family.

The tests `smooth_substitution` and `pasted` restrict a single chosen
inverse. They check both homotopies along successive site and cube maps
and uniqueness of restriction through the composite display squares.
For independently packaged maps, the transfer step only needs comparison
by paths.

## Comparison with the native proofs

The [De Morgan inverse](../../SquareKit/Internal/Cubical/NativeUnivalenceInverse.lean)
compares complete reindexed equivalence sections. Its
[total argument](../../SquareKit/Internal/Cubical/NativeUnivalenceTotals.lean)
contracts based paths, transfers contractibility to based equivalences by
a retraction and uses contractibility of both totals. The
[Cartesian completion](../../SquareKit/Internal/Cubical/CartesianUnivalenceCompletion.lean)
follows that outline with its own path contraction and
[relative fiber extension](../../SquareKit/Internal/Cubical/CartesianContractibleTotals.lean).

The mixed proof retains based contraction and comparison of whole witnesses.
Here the maps and homotopies must also respect smooth site restriction.
The local reverse map lifts the filled Glue line to retain the prescribed endpoint
patches. To change presentations we evaluate on common pullbacks and lift
a homotopy of functions to the chosen witnesses. Cancellation then uses only
the contraction of the based path total. It bypasses the step of contracting
the based equivalence total in both native proofs.

## Filled codes and forgetting patches

Keep the same u and W. Now take any two maps into baseCodes and any
pullbacks of decoderMap. These names specify composition. Their decoded
fibers are u-small and the internal equivalence object is the same one
on the two displays. No patch operation or lift to V is assumed.

* [filled_right](../../SquareKit/Internal/Cubical/SmoothFilledUnivalence.lean)
  reads the generic internal equivalence and uses `code_path_transport`,
  the two-endpoint specialization of `common_code_transport`. Apply the
  Glue computation to the forward decoder lift. This gives a path from
  the input function to the transported function. Reverse it and apply
  `Witness.lift_of_lawful` to obtain the right homotopy.
* The witness lift uses only the composition part of the
  [internal closure constructions](../../SquareKit/Internal/Cubical/SmoothInternalClosure.lean).
  Pull the endpoint compositions to the function object. Paths and sums
  give composition on each displayed homotopy fiber. Paths, sections and
  sums then give composition on the contractions. Taking sections over the
  target suffices to lift through the forgetful map to functions, with
  both witnesses prescribed.
* [Witness.of_right](../../SquareKit/Internal/Cubical/SmoothUnivalence.lean)
  uses the right inverse at fixed and moving endpoints and the cancellation
  argument above. The filled instance uses `universeComposition_lawful`
  on baseCodes. The local instance uses `localComposition_lawful` on V.

For endpoints already lifted to V, paste their squares with `forget_square`.
The local composition is the pullback of the filled one. Finishing the empty
box and projecting its result gives **equality of transport functions**
(`forget_transport`). On the entire local path object, `forget_equivalence`
projects a line by dropping patches. Evaluation on the common pullbacks
gives equality after forgetting witnesses. The two complete equivalences
are joined by a path over that common function. This makes no claim of
equality between independently chosen contractions.

The [examples](../../Examples/SmoothUnivalence.lean) show the projected
scalar loop still moves zero. For arbitrary filled codes they also compare
successive changes of smooth and cube coordinates with the composite
on both inverse homotopies and the line returned by the inverse.
Neither result adds a premise to the crisp fragment in #803.

## Forgetting patches on fixed-endpoint paths

Fix two **local** codes c₀ and c₁ over W. The projection
[PatchCode.pathProjection](../../SquareKit/Internal/Cubical/SmoothPatchPaths.lean)
takes a path between them to its underlying filled path. It is the map
used in `forget_equivalence`. The theorem `path_equivalence` gives a
vertical inverse over W whose composite in the filled path display is
identity by equality. This only concerns paths between the two specified
lifts. It supplies no patch on an arbitrary filled code.

The proof compares lifts directly.

1. Apply [lift_line](../../SquareKit/Internal/Cubical/SmoothPatchConnection.lean)
   to the generic filled path. The lifted line has the prescribed local
   endpoints and projects to that filled path at every coordinate.
   Encoding it once gives a section. Equality of the base and the decoded
   line proves the strict section law by `Vertical.Along.line_ext`.
2. Given two local paths x and y with the same projection, deform x to y
   pointwise by `vertical`. In parallel deform y to itself by the same
   construction. A self-deformation could move. But the two endpoints of
   x match those of y, so `vertical_pre` makes their endpoint histories
   agree exactly. Both deformations end at y.
3. [Witness.parallel](../../SquareKit/Internal/Cubical/SmoothWitnessComparison.lean)
   compares the starting paths relative to both endpoints. Encoding that
   square gives a path in the local path display over W. Apply this to the
   lift of the projection of x and x itself. In fact any strict section
   gives such an inverse.

Lifting and joining patch choices use composition of the forgetful map
`drop` and its homogeneous part for changing endpoints. The relative
comparison uses composition on the local code object V through the
induced path display. There is no need to paste inverse homotopies on
the internal equivalence object. The comparison fixes the endpoints and
the parameter in W. It does not assert that the entire projected filled
path stays fixed during the comparison.

[patch_substitution](../../Examples/SmoothUnivalence.lean) checks that
restricting the chosen lift and the local homotopy along successive smooth
and cube maps agrees with direct restriction along the composite. It also
checks the projected lift and both ends of the restricted homotopy.
