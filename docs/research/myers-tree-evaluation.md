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
assumption (`Points.j_mono`). The reverse composite on V still requires a homotopy relative to j.
A motive over the whole tree space needs dependent patch and composition
operations. Deriving those from locality and filling, the universe
constructions, uniform Flat–Path equivalence and source rules remain open.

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
to every point of a covered stage. It supplies part of the data needed
to construct dependent patches for point families. It does not yet lift
the inverse path in those families or establish the reverse point recovery.
