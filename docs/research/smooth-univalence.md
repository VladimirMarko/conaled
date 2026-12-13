# Transport in the smooth mixed local universe

[Issue #851](https://github.com/VladimirMarko/conaled/issues/851) reaches a
partial inverse. Both maps exist internally. The round trip on equivalences
is homotopic to a map that fixes the function exactly. Two comparisons remain
open before one can conclude univalence.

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
preserve either operation. The target has local operations and u-small fibers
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

## Where the native proofs stop transferring

The [De Morgan inverse](../../SquareKit/Internal/Cubical/NativeUnivalenceInverse.lean)
compares complete reindexed equivalence sections. Its
[total argument](../../SquareKit/Internal/Cubical/NativeUnivalenceTotals.lean)
contracts based paths, retracts their total onto based equivalences using
that comparison, then uses contractible totals. The
[Cartesian completion](../../SquareKit/Internal/Cubical/CartesianUnivalenceCompletion.lean)
uses the same outline with its own path contraction and
[relative fiber extension](../../SquareKit/Internal/Cubical/CartesianContractibleTotals.lean).
Both identify the actual forward map under change of presentation before
specializing the moving endpoint. Neither native section comparison consumes
mixed natural transformations with site restriction and patch choices.

1. Put E = EquivalenceSpace.total t a and F = forget t a. The endpoint y of
   `local_beta` satisfies y ≫ F = F. The next bounded problem is
   `WitnessComparison t a`. Connect any such y to identity by a line over
   F, uniformly on E. Try extending the two prescribed contractions over
   the cylinder of E, retaining their centers **and paths** on both faces.
   [DisplayedFiber.contract](../../SquareKit/Internal/Cubical/SmoothContractFiber.lean)
   constructs a contraction from a center. It does not interpolate two
   prescribed contractions. `right_inverse_of_comparison` proves the exact
   reduction. Even the instance for this y would suffice.
2. A right inverse alone leaves the composite on arbitrary paths unchecked.
   With the first comparison, take a moving **source** and fixed target to
   match [Based.contraction](../../SquareKit/Internal/Cubical/SmoothBasedPath.lean).
   The next required implication is that a map over the moving code object
   between displays with contractible totals over W has a vertical inverse
   over the moving code object, assuming lawful compositions. Apply it after
   contracting the equivalence total by the retract, then restrict to the
   given source. Compare the resulting packaged map with the one chosen for
   the fixed pair, including its witnesses. Function naturality alone
   does not settle this last step.

These are gaps in this proof strategy. They do not refute either universe's
univalence or impose any condition on the crisp fragment in #803.
