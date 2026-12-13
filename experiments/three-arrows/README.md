# Three arrows in two levels (#894)

## Status

The two files here are frozen evidence for a bounded experiment. The Agda probe runs against the [external Myers archive](../../docs/history/myers/README.md) with Agda 2.8.0.2. It is outside the approved conaled library, carries no conaled or Felix standards approval and has no library build target or support commitment. The Lean probe uses existing library constructions. Neither file is a production API.

Keep the external reference for comparison. Any proposal to maintain Agda needs a concrete consumer, a replayable build and independent review of its design and proofs against the same conaled and Felix architectural requirements as other library code.

Lean can already retain observable loop labels. Neither test calls for maintaining a second proof environment or a new general diagram interface.

## What survives restriction

For f, g, h in travel order, the first coordinate sits nearest the target. Write A for the arrow action and B for the two-arrow edge. The restrictions of the three-arrow cell at input a are entire functions.

| Fixed coordinate | Zero | One |
|---|---|---|
| First | B(h∘g,f)(a) | j ↦ A(h)(B(g,f)(a)(j)) |
| Second | B(h,g∘f)(a) | B(h,g)(A(f)(a)) |

In ThreeArrows.agda, Square specializes the archived zero-face and one-face laws. These equalities need witnesses for an arbitrary diagram. Evaluating one witness from each row at the shared vertex and composing through the original cell proves all four corner equations. No choice of filler follows from those equations.

The terminal category forces identity insertion at every position. On the circle each added coordinate rotates the output once. At base the closed square reduces to two successive rotations and all four edges reduce to loop by strict reflexivity. The strictly embedded constant diagram has the same individual arrow actions and a constant boundary. Winding distinguishes their selected edges. Even retaining **all** cubical actions leaves a choice of unit. The two rotation diagrams active and quiet have identical actions at every degree but their paths of functions evaluate at base to winding one and zero. This distinguishes specified data, without classifying diagrams up to equivalence. The unit field imposes no strict degeneracy rule. Insert also specializes both splitting faces to an identity between arbitrary f and h. The edges involving that identity remain in the result.

## What computes

For a category with objects and homs at ℓ the diagram lives in outer SSet at ℓ+1. Dim and Position are outer indices. Values, chains and cubes are inner at ℓ. Strict equality of wrapped functions is proof irrelevant. A Cubical path of functions can carry winding. A family of strict pointwise equalities needs strict extensionality to recover a strict function equality. Ordinary inner funExt supplies a path.

The bounded rotations compute without assumptions. To package all dimensions, Circle takes StrictCubicalExtensionality (including interval and path extensionality). Under a residual interval binder, contract and split lift the inductive equality with interval-ext, using map-face and a separate compatibility of postcomposition with splitting. The mapping diagram also takes StrictFunctionExtensionality. These parameters are hypotheses, without supplied global inhabitants.

For an arbitrary input diagram, mapping out into Y at k computes by strict reflexivity to k applied to the original cell with **both coordinates reversed in order**. Testing generically avoids hiding an incorrect swap behind symmetry. At the identity map of the circle the induced unit still computes to winding one. At the next level, drop-square applies the actual colimit presentation's stage-square 2. Dropping from the stage-three observation to stage two agrees by inner path with observing the restriction along inclusion. The archive converts transition-computation from strict equality to a path. This uses a proved comparison, without assuming definitional equality or reconstructing the colimit universal property.

## Lean comparison and reuse

ThreeArrows.lean uses SquareKit's Cartesian GroupSystem on pairs of Boolean vertices. In a commutative group the potential at (i,j) multiplies the labels selected by the two bits. Horizontal and vertical restrictions are the complete based edges with respective labels a,b. All vertex restrictions agree with the trivial square. A nonidentity label distinguishes whole squares. Taking both labels to be the generator in the additive integers written multiplicatively models the winding observation. GroupNerve.square_rigidity also rules out connecting unequal labels with a square constant on both sides. Reindexing by swap reverses labels and mapping a homomorphism acts on both labels. This tests the data underlying the group nerve, without constructing an equivalence to the circle or a Lean bar construction.

Lean equality of cells works for external laws. Using proofs of equality between vertex values as the inner paths would lose labels by proof irrelevance. SquareKit/Internal/Cubical/NativePathAssociativity.lean illustrates the extra endpoint transports for actual dependent semantic paths. SquareKit/FiniteOverlap/CompositionSquares.lean works with strictly increasing indices and cannot test insertion. Leave normalization there to #744.

Share chain order, contraction, splitting and restriction identities in a future language. A second consumer still needs its own cell action, compatibility of restriction with composition, and chosen unit path. Mapping out adds order reversal and function extensionality, while staged realization adds the transition proof. Agda's explicit type on a wrapped interval lambda and Lean's extensionality and simplification steps are elaboration costs. Choosing a model of paths and proving those comparisons are mathematical costs. Pursue a Lean interpretation when a consumer needs these computations beyond the nerve.

## Replay

Using the verified reference extraction and compiler from [the recovery guide](../../docs/history/myers/recovery.md), copy ThreeArrows.agda into the extraction root. From that root with the compiler at ../agda run

```sh
set -eu
export AGDA_DIR="$PWD/config" Agda_datadir="$PWD/data"
mkdir -p "$AGDA_DIR" "$Agda_datadir"
echo "$PWD/vendor/cubical/cubical.agda-lib" > libraries
for f in src/Orbifolds/Coherent/HomotopyCoherentDiagrams.agda \
         src/Orbifolds/Coherent/HomotopyCoherentColimitPresentation.agda ThreeArrows.agda
do
  ../agda --no-default-libraries --library-file libraries --safe --cohesion --two-level \
    -i src -i vendor/cubical -i . "$f" +RTS -M6G -RTS
done
```

The two archive roots passed independently of the old receipts, sharing fresh interfaces. The example passed afterward. In the prepared conaled checkout, run `direnv exec . lake env lean /path/to/ThreeArrows.lean` with SquareKit.Internal.Cubical.GroupoidNerve built.
