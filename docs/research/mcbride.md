# What a derivative remembers

Start with a pair containing the same value twice. Removing the left copy
and removing the right copy leave different instructions for putting it
back. Counting gives two. Substituting by variable name could replace both.
These distinctions matter for the scan library, polynomial jets and the
language programme.

## Which variable are we differentiating?

[McBride's extended abstract](https://citeseerx.ist.psu.edu/document?doi=7de4f6fddb11254d1fd5f8adfd67b6e0c9439eaa&repid=rep1&type=pdf)
computes a type of contexts and a plugging operation by induction on
regular type expressions. A constant has no positions, the variable has
one empty context, sums preserve the chosen branch and products keep the
untouched sibling. Composition selects an outer position and then an
inner one. [Elliott's implementation](https://conal.net/blog/posts/differentiation-of-higher-order-types/)
also calculates plugging through the functor combinators.

For a least fixed point T = μY.F(X,Y), put A = ∂X F(X,T) and
B = ∂Y F(X,T), taking the partials before substitution. Following
one X down the tree gives either A here or B and another search.
The least solution of C ≅ A + B × C is List B × A. Stopping at a
whole subtree instead gives just List B, including the empty path.
For lists, F = 1 + X × Y. An element context keeps the prefix and
suffix. A tail context keeps only a prefix.

* [ScanPlan](../../Applications/Parallel/ScanPlan.lean) has layer
  1 + 1 + Y² + Y². Differentiating in Y gives exactly the four choices
  with a sibling in [ScanSearch](../../Applications/Parallel/ScanSearch.lean).
  Its `plug_append` already composes paths. A future generic derivation
  should recover that equation, the constructor tags and the outermost-first
  order. The search bounds in `mem_contexts` remain separate.
* [Shape.Data](../../Applications/Parallel/Shape.lean) asks about data
  leaves instead. For Dₛ(X) = s.Data X, test the proposed equivalence
  ∂D₍ₛ.subst t₎(X) ≃ (∂Dₛ)(Dₜ(X)) × ∂Dₜ(X).
  Its correctness test is that plugging directly agrees with plugging
  inside, plugging outside, then applying `join`. Require both inverses
  on contexts. Test an empty inner shape and a pair of pairs with equal
  entries. The latter has four addresses even when all values agree.

## From positions to other derivatives

[Abbott, Altenkirch, Ghani and McBride](https://people.cs.nott.ac.uk/psztxa/publ/tlca03.pdf)
give a semantic account with shapes and positions. For a family P of
positions with decidable equality in each shape, write

    F(X)  = Σ s. (P(s) → X)
    ∂F(X) = Σ s. Σ p : P(s). ({q : P(s) | q ≠ p} → X).

Splitting off the value at p gives an equivalence between ∂F(X) × X
and a filled structure with a marked position. Plugging forgets the mark.
This explains why a bare plug function is too weak a specification.

For finitely many shapes with finite positions and |X| = n, counting
contexts gives the formal derivative of Σₛ x^|P(s)| evaluated at n.
A shape with k+1 slots contributes (k+1)nᵏ. Empty shapes contribute
zero. One shape of each size 0 through m gives precisely the shifted
sum in [derivative_geom_eval](../../SquareKit/FiniteSums.lean).
This would be a small first theorem connecting the libraries. General
recursive types may have infinitely many shapes.

Iterate the construction to select **ordered distinct** slots. In a product,
partition the ordered marks between the two factors, preserving order
within each. This predicts the multiplicities already checked numerically
and algebraically by [ShuffleJets](../../Examples/ShuffleJets.lean).
For X² the second derivative has two orders, while the coefficient of
h² in (x+h)² is one. A proposed higher-order bridge should exhibit the
partition bijection before counting. [Jets.jet_correct](../../Applications/AD/Jets.lean)
connects the resulting real polynomial calculus to iterated analytic
derivatives. Counting loses the address and sibling data.

Other comparisons need different observations.

* [DMap](../../Applications/AD/Core.lean) certifies a continuous linear
  derivative. [AlgebraicDerivative](../../SquareKit/AlgebraicDerivative.lean)
  extracts an infinitesimal coefficient via the KL inverse. For a smooth
  binary operation at fixed inputs, one can vary each slot separately
  and add the two linear contributions by linearity on a product.
  The context chooses the slot. The operation supplies its sensitivity.
  Even for multiplication the two slots can have different weights.
* [Word series](../../Applications/Convolution/Series.lean) consume a
  specified leading letter. Their product rule is
  δₐ(fg) = f([])·δₐ(g) + δₐ(f)g. The second factor can consume first
  only after an empty left parse. Even with [parse witnesses](../../Applications/Languages/WitnessTrie.lean),
  consuming the first a in aa leaves one suffix. Removing an arbitrary
  occurrence admits two addresses. A list context with empty prefix
  models the boundary choice, provided the removed letter matches.
* [Incremental replay](../../Applications/Incremental/Pass.lean) must
  agree with recomputation after finite changes. A path identifies where
  to edit. To justify reuse, prove that interpreting each frame on a
  replacement result agrees with interpreting the rebuilt parent, then
  compose up the path. Cached siblings need a validity invariant.
  No cost bound follows from the path alone.

## Opening a binder during a transformation

[McBride and McKinna (2004)](https://doi.org/10.1145/1017472.1017477)
distinguish variables free *for the current task* from those still bound
inside the term. Keep bound references as indices. On entering a binder,
open its body with a fresh name, work with that name, then abstract it
again on exit. Their [hierarchical names and zipper application](https://www.research.ed.ac.uk/en/publications/functional-pearl-i-am-not-a-number-i-am-a-free-variable/)
make this particularly useful for revisiting a subterm. A printed spelling
alone cannot identify the binder.

[DependentTheoryMaps.Expr](../../SquareKit/DependentTheoryMaps.lean)
already gives each argument variables `Fin (S.binds s i) ⊕ V`.
`lift` keeps local slots and weakens substitutions for outer variables.
[Positions.uses](../../SquareKit/DependentTheoryMaps/Positions.lean)
skips local slots and retains repeated free occurrences. Try a named view
only where a transformation benefits from opening a scope. For a single
binder, rename the local slot to a fresh atom and outer atoms to themselves.
Closing should recover the body given freshness. In the opposite direction
require that any newly introduced atoms are accounted for in the outer
scope. Test that changing the fresh choice leaves the reclosed result
unchanged. That last law constrains the transformation too.

Use the [correspondence trial](language-programme/correspondence.md) as
an independent oracle. Open the outer parameter of `λ x. λ y. x` and
reclose across `y`. The result must refer to index 1, while replacing
the body by `y` gives 0. Also test a later parameter type mentioning
an earlier one. Compare the complete projected trees and preserve the
[resolver's](../../experiments/expressions/correspondence/Source.lean)
duplicate-local rejection. This would test an editing operation beyond
the existing one-way resolution. It gives little reason to change a
frontend that only resolves and emits once.

The second paper's representation and motivation are from the authors'
abstract. The full text was unavailable. The laws and trial here are
proposals for this repository.

## The joint experiment

[Positions.uses_subst](../../SquareKit/DependentTheoryMaps/Positions.lean)
already expands each free occurrence into the ordered uses of its image.
Refine that equation to an equivalence of occurrences with paths.
For each free leaf in a substituted term, recover the source occurrence
and the occurrence in its substitution image. An unused variable gives
no path. Substituting a two-use image at two sites gives four paths.
Projecting these paths in traversal order should recover the existing
list equation, including the inherited label when the image is a variable.

To edit one of those four leaves under binders, index each frame by the
outer and child scopes. Compose frames only where scopes match. Prove
plugging commutes with renaming, lifting at each binder. Check that opening
and reclosing changes only the selected occurrence against the independent
reader above. A dependent change to a binder domain can invalidate the
body and requires rechecking. The [earlier assessment of dependency holes](calculus-satisfaction-and-transport.md#dependency-holes-and-one-hole-contexts)
still applies.

This is the larger opportunity. Derive how a local choice travels through
composition, then prove what each interpreter retains. Start with the
shape and counting tests. Add scope machinery when an actual transformation
needs it, measuring the lifting and freshness proofs it saves against the
new round trips. Keep the current resolver as a control.
