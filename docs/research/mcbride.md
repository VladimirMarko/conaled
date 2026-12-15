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
  leaves instead. For Dₛ(X) = s.Data X, the [experiment](#checking-the-experiments) proves the following equivalence as a special case.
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
The [counting experiment](#counting-the-two-sides) proves this connection. General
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
The [experiments below](#which-reference-changed) refine this equation
to an equivalence on labelled occurrences and prove existence of an edit
at each selected position. They use the original finite binding syntax.
Testing the cost of opening and reclosing names in an author transformation
remains a separate question. A dependent change to a binder domain can
invalidate the body and requires rechecking. The [earlier assessment of dependency holes](calculus-satisfaction-and-transport.md#dependency-holes-and-one-hole-contexts)
still applies.

## Further work by McBride

* In [∂ for Data](https://people.cs.nott.ac.uk/psztxa/publ/jpartial.pdf),
  Abbott, Altenkirch, Ghani and McBride use linear maps of containers to
  characterize differentiation. They derive the chain rule and laws for
  initial algebras and terminal coalgebras. A useful test of a proposed
  implementation is whether it preserves each remaining position exactly
  once when plugging, even when all labels coincide.
* [Clowns to the Left of me, Jokers to the Right](https://personal.cis.strath.ac.uk/conor.mcbride/Dissect.pdf)
  generalizes the one-hole context of a polynomial functor to a dissection.
  With left-to-right traversal, a list dissection stores a prefix of
  outputs and a suffix of inputs. Equating the two element types recovers
  the derivative. Try a pass that translates each row to a different type
  and prove that resuming from the cut gives the same result as a whole
  traversal. An edit invalidating earlier outputs needs a separate argument.
* [Type-Preserving Renaming and Substitution](https://personal.cis.strath.ac.uk/conor.mcbride/ren-sub.pdf)
  instantiates one traversal twice for intrinsically typed simply typed
  lambda terms. Test whether the same lifting operations can support
  traversal of scoped paths and terms. The finite binding signature here
  specifies scope without supplying an object-language typing derivation.
* [Everybody’s Got To Be Somewhere](https://arxiv.org/pdf/1807.04085)
  uses co-de-Bruijn syntax to record exactly which variables each subterm
  uses, with a thinning into the ambient scope. Compare this support with
  the image of the free occurrence list. A term using x twice and one
  using x once have the same support. Keep the ordered occurrence paths
  for edits and use support to justify skipping unaffected subterms.
* [Ornamental Algebras, Algebraic Ornaments](https://personal.cis.strath.ac.uk/conor.mcbride/pub/OAAO/Ornament.pdf)
  relates a refinement to a forgetful fold and derives indexed data from
  an algebra, as with lists indexed by length. A possible client is a
  recipe indexed by its computed shape. Test erasure back to the original
  recipe and agreement of the index with its shape. The shape alone
  cannot recover all the recipe choices.

## Checking the experiments

Run from the repository root in the development shell.

```sh
set -eu
lake build Applications.Parallel.Shape SquareKit.DependentTheoryMaps.Positions SquareKit.FiniteSums
out=$(mktemp -d)
trap 'rm -f "$out/Occurrences.olean" "$out/Dissection.olean"; rmdir "$out"' EXIT
src=experiments/derivatives
lake env lean -R "$src" -o "$out/Dissection.olean" "$src/Dissection.lean"
LEAN_PATH="$out" lake env lean "$src/Counting.lean"
lake env lean -R "$src" -o "$out/Occurrences.olean" "$src/Occurrences.lean"
LEAN_PATH="$out" lake env lean "$src/Site.lean"
```

These are standalone Lean experiments. Each file prints the axiom
dependencies of the main results. The observed union was `propext`,
`Classical.choice` and `Quot.sound`. They do not change the integrated
library or its audit coverage.

### Processing a shape from left to right

[Dissection](../../experiments/derivatives/Dissection.lean) checks the
shape proposal above for two different element types. The prefix can already contain outputs while the suffix still
contains inputs. The equivalence `chain` works before interpreting either.
The law `plug_chain` accepts two arbitrary maps into a common result type.
Setting both to the identity gives ordinary plugging. The empty inner shape
has no cuts. Two cuts remain distinct even when plugging gives the same pair.

The [incremental row work](https://github.com/VladimirMarko/conaled/issues/1086)
needs two cuts and translation by byte extent. A better fit for a single
cut is migration from raw items to annotated ones. In `advance`, appending
the processed focus to the prefix preserves the flattened observation
whenever processing preserves each item's interpretation. The example
adds a Boolean annotation to a number. This proves one step on the list view.

The shape itself admits a reversible step. Write D for the data functor
and K for the dissection at A and B. Then `step` witnesses

    D(B) + A × K ≃ D(A) + B × K.

Start with untouched data or resume with one processed item. Either
finish or expose the next input and its context. The proof of
`step_correct` reconstructs identical data in the common interpretation
before and after each step, including a transition across a product
boundary. This gives no bound on the cost of crossing that boundary.

### Counting the two sides

[Counting](../../experiments/derivatives/Counting.lean) derives `balance`
by counting that equivalence over finite alphabets of sizes a and b.
With n leaves and k contexts this gives

    bⁿ + a k = aⁿ + b k.

For unequal sizes this determines the divided difference of the power
function. At a = b the equation is true for every k. The separate
structural induction `count_cut` computes the diagonal count as the formal
derivative of Xⁿ evaluated at a, in any commutative semiring. Take natural
coefficients to retain the exact count. A leaf admits one empty context
even over the empty alphabet. A pair over a singleton admits two.

The theorem `geometric` takes any family with one shape of each size
from zero through n. It counts the dependent sum of their cuts and
applies the library's geometric derivative theorem over the integers.
It imposes no particular nesting of products.

### Which reference changed?

The [proof selection trial](https://github.com/VladimirMarko/conaled/issues/1040)
can distinguish interchangeable witnesses. Two different questions arise
even for the simpler binding signature used here.

1. Where did an output occurrence come from?
   [Occurrences](../../experiments/derivatives/Occurrences.lean) represents
   an index by skipping list heads until selecting one with the requested
   variable and label. The equivalence `substitution` splits this index
   into a source site and an index within its image, inheriting the label
   at the source site when the image is a variable. In the two-by-two
   example the third equal output is the first use at the second site.
   Empty images contribute no choices.
2. What may change at a specified syntax path?
   [Site](../../experiments/derivatives/Site.lean) selects a child at each
   application, lifting the free variable past that child's bound slots.
   `restore` puts the original variable back. `sibling` leaves every other
   child alone. `natural` commutes with arbitrary renaming, including
   merging names. `uses_edit` fixes the prefix, label and suffix of the
   ordered free uses uniformly over all replacements. A checked example
   changes only the second of two initially identical references.

The bridge is `edit_origin`. Invert the occurrence equivalence, split
at the resulting index, then apply `locate` to obtain a path realizing
that precise split for every replacement. The substituted example changes
only the third of four identical entries. Even if the variable type has
only one value, `mark` makes a chosen index visible by first embedding
all names into `Option` and using `none` at the focus.

These existence proofs do not give an executable path selector or prove
path uniqueness. Neither experiment validates a source parser or retypes
a dependent body. Keep the independent reader and the proof selection
checks in place.
