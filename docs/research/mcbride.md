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
  The [recursive path comparison](#recursive-paths-in-scan-plans) recovers
  `plug_append`, the constructor tags and the outermost-first order.
  The search bounds in `mem_contexts` remain separate.
* [Shape.Data](../../Applications/Parallel/Shape.lean) asks about data
  leaves instead. For Dₛ(X) = s.Data X, the [chain rule](#processing-a-shape-from-left-to-right)
  specializes to the equivalence below.
  ∂D₍ₛ.subst t₎(X) ≃ (∂Dₛ)(Dₜ(X)) × ∂Dₜ(X).
  Plugging directly agrees with plugging inside, plugging outside,
  then applying `join`. Both inverses hold on contexts. An empty inner
  shape has no addresses. A pair of pairs has four addresses even when
  all values agree.

## From positions to other derivatives

[Abbott, Altenkirch, Ghani and McBride](https://people.cs.nott.ac.uk/psztxa/publ/tlca03.pdf)
give a semantic account with shapes and positions. For a family P of
positions with decidable equality in each shape, write

    F(X)  = Σ s. (P(s) → X)
    ∂F(X) = Σ s. Σ p : P(s). ({q : P(s) | q ≠ p} → X).

Splitting off the value at p gives an equivalence between ∂F(X) × X
and a filled structure with a marked position. Plugging forgets the mark.
The [universal property](#what-makes-plugging-universal) rules out copying a filler and losing a sibling.

For finitely many shapes with finite positions and |X| = n, counting
contexts gives the formal derivative of Σₛ x^|P(s)| evaluated at n.
A shape with k+1 slots contributes (k+1)nᵏ. Empty shapes contribute
zero. One shape of each size 0 through m gives precisely the shifted
sum in [derivative_geom_eval](../../SquareKit/FiniteSums.lean).
The [counting theorem](#counting-the-two-sides) proves this connection. General
recursive types may have infinitely many shapes.

Iterate the construction to select **ordered distinct** slots. In a product,
partition the ordered marks between the two factors, preserving order
within each. The [partition equivalence](#ordered-holes) explains the
multiplicities in [ShuffleJets](../../Examples/ShuffleJets.lean).
For X² the second derivative has two orders, while the coefficient of
h² in (x+h)² is one. [Jets.jet_correct](../../Applications/AD/Jets.lean)
connects the resulting real polynomial calculus to iterated analytic
derivatives. Counting loses the address and sibling data.

Other comparisons need different observations.

* [DMap](../../Applications/AD/Core.lean) certifies a continuous linear
  derivative. [AlgebraicDerivative](../../SquareKit/AlgebraicDerivative.lean)
  extracts an infinitesimal coefficient via the KL inverse. For a smooth
  binary operation at fixed inputs, one can vary each slot separately
  and add the two linear contributions by linearity on a product.
  The context chooses the slot. The operation supplies its sensitivity.
  The [finite product proof](#what-weights-a-hole) checks this for both AD modes.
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

The [June 2004 draft transcription](https://paperzz.com/doc/8597369/i-am-not-a-number--i-am-a-free-variable)
makes the freshness condition concrete. Each construction extends its
own path of names. If neither of two paths is a prefix of the other,
extending them preserves that independence. In the weakening example
the constructor can thus open a sequence of binders and add another
hypothesis using separate branches of its name supply. Reusing the same
branch for two edits loses that guarantee. Even independent paths give
no guarantee that a reference survives reordering. The occurrence laws
and trial here address that separate question in this repository.

## The joint experiment

[Positions.uses_subst](../../SquareKit/DependentTheoryMaps/Positions.lean)
already expands each free occurrence into the ordered uses of its image.
The [scoped editing laws](#which-reference-changed) refine this equation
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

## Library boundaries and checks

All four [original experiments](https://github.com/VladimirMarko/conaled/tree/fd860767126dba83a476f2fae34a7332c557ed75/experiments/derivatives)
now have integrated clients. The dissection module depends on the shape
operations. Counting uses its traversal equivalence and imports polynomial
machinery separately. The finite binding library keeps ordered occurrence
indices independent of syntax paths. The path library consumes those indices
in `edit_origin`. These two uses of a position require different observations.
A dissection stores the remaining data. A free-use index refers back to an
existing term and skips locally bound slots.

From the repository root in the development shell, build both clients
with `lake build Examples.Dissection Examples.ScopedSites`. Run
`./check.sh` for the integrated build and exhaustive proof audit.
The cases are [named private theorems](retained-examples.md) so they
remain visible to the audit. There is no separate experiment to replay.

| Original file | Checked client | Retained cases |
|---|---|---|
| Dissection | [Shape cases](../../Examples/Dissection.lean) | Seven cover the empty inner shape, equal fillings, distinct sides, annotation, crossing a product, four nested choices and the interpreted step. |
| Counting | [Cardinalities](../../Examples/Dissection.lean) | Three cover an empty alphabet, a singleton pair and three heterogeneous cuts. |
| Occurrences | [Indices](../../Examples/ScopedSites.lean) | Seven cover skipping an equal entry, an empty image, repeated uses, hidden locals, inherited labels, the third origin and the inverse index. |
| Site | [Edits](../../Examples/ScopedSites.lean) | Five cover editing the second child, editing at a specified split, merging names, preserving neighbors and finding the third use via its origin. |

### Processing a shape from left to right

[Dissection](../../Applications/Parallel/Dissection.lean) checks the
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

[Counting](../../Applications/Parallel/DissectionCounting.lean) derives `balance`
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

### Recursive paths in scan plans

A scan recipe can compose two subplans or take their product. Even
if the resulting shapes coincide, the recipes can compute differently.
A subtree edit must remember the recipe constructor as well as the side.

Take an isomorphism from one container layer P over T back to T. A
[valid path](../../Applications/Containers/Path.lean) either stops
at the root or states the current constructor, picks a child, and
continues in that actual child. The equivalence `locations` turns
a tree and such a path into a list of derivative frames and the
focused subtree, and back. Each frame contains the selected constructor
and position together with every other child. `layer` executes the
universal plug. Rebuilding folds from the inside out, so the
outermost frame comes first and `rebuild_append` nests the right
path inside the left.

The proof uses induction on finite paths. It works for any layer
isomorphism. It neither constructs an initial algebra nor proves the
existence of an interpreter for arbitrary recursive equations. Given
an interpreter that respects a layer, `reuse` allows the sibling
results to be cached. Each cached frame must be the image of its actual
frame under that interpreter. The equation gives no bound on sharing,
recalculation cost or the time required to check the invariant.

[ScanDerivative](../../Applications/Parallel/ScanDerivative.lean)
takes the two nullary and two binary constructors of `ScanPlan`.
There is no way to descend from `empty` or `leaf`. Each of `prod`
and `comp` gives two choices and stores one sibling. The equivalence
`frames` recovers the four existing search frames. `plug_path`
recovers the executable action and `bounded` transports both conditions
in `mem_contexts`. The search still supplies the alphabet and length
bound. `reuse_shapes` specializes the cache law to computing shapes.

Run `lake build Examples.ScanDerivative` for the
[checks](../../Examples/ScanDerivative.lean). Swapping two frames
changes the root constructor. Descending into two equal siblings
distinguishes addresses while rebuilding the same plan. Stopping at
the root needs no frame. A hole for a stored parameter would also
require the final choice of a parameter position at the stopping node.

Dixon, Hancock and McBride’s draft
[Why walk when you can take the tube?](https://personal.cis.strath.ac.uk/conor.mcbride/pub/Holes/Holes.pdf)
uses the same order of frames for syntax generated by a signature.
In the [literate program](https://personal.cis.strath.ac.uk/conor.mcbride/pub/Holes/Holes.lhs),
`Tube` plugs the tail before the head. Their `Underground`
representation goes further. A closed term is stored whole. With just
one open child, the constructor and closed siblings can be prepended
to that child's path. Multiple open children require a junction.
This suggests a test for substitution through sparse syntax. Establish
which siblings are closed under the intended substitution first.
Two uses of the same variable in different children still need a
junction. A scan path alone supplies no such closedness evidence.

### Where two edits meet

Consider two equal children of a product inside a composition. Each
child is two steps from the root. Rebuilding one path and then the
other applies four constructors. Sharing the descent applies just two,
one for the product and one for the composition.

[Junction](../../Applications/Containers/Junction.lean) starts with
two valid addresses in the same tree. Neither may prefix the other.
For equal addresses two replacements can disagree. Editing an ancestor
can remove the other address altogether. Under the prefix condition,
`factor` recovers the original tree from two focused subtrees and
one fork. `longest` shows that every common prefix ends at or before
the fork's stem. Immediately afterwards two different children of the
same constructor are selected. Only the complement of these two slots
stores siblings at the junction. The remaining two paths lie in
different children.

`Edit` specifies a single replacement by an ordinary path of frames.
The result is unique by the one-hole equivalence. The two orders in
`commute` both admit valid intermediate edits and end in the shared
rebuild. This covers a junction at the root or either focus immediately
below the junction. A unary layer has no such fork.

With correct interpretations of all the saved siblings, `reuse` gives
the same result in the target algebra. The measured folds count each
application of that algebra once. Compared to rebuilding each path
independently, `savings` removes the length of the common stem plus one
application at the junction. This counts work after the fork is known.
The [scoped editor](https://github.com/VladimirMarko/conaled/issues/1119)
still has to establish support and transport binders. The
[row index](https://github.com/VladimirMarko/conaled/issues/1121) has
summary and rebalancing costs. No bound here estimates either workload.
Run `lake build Examples.ScanJunction` for the
[scan checks](../../Examples/ScanJunction.lean).

### What makes plugging universal?

Try filling a pair by returning the new value twice. This commutes with
every relabelling, yet loses the old sibling. The [counterexample](../../Examples/ContainerDerivative.lean)
uses positions themselves as test labels to expose the loss.

[Linear](../../Applications/Containers/Linear.lean) uses Mathlib's
`PFunctor` in the smallest type universe. For each source shape, a linear
map chooses a target shape and a bijection from source to target positions.
Its inverse reads the source data, in the direction used by
[Abbott et al., §5](https://people.cs.nott.ac.uk/psztxa/publ/jpartial.pdf#page=14).
Equality is pointwise equality of these dependent pairs. Compare the
chosen shapes first, then the position bijections after transport.

Write `extra P` for P times the variable. Its positions are the old
positions with one new point `none`. For a target Q, `D Q` chooses a
shape and one of its positions and keeps the complement. Theorem 5.1
becomes the equivalence `transpose`

    Linear (extra P) Q ≃ Linear P (D Q).

Where did the added point go? Its image determines the hole.
`Equiv.optionSubtype` restricts the bijection to exactly the other
positions and reconstructs it in reverse. The paper requires decidable
equality within each target position fibre. Here classical decidability
makes the definition noncomputable. No finiteness or equality test on
labels is needed.

`factor` identifies the inverse with extending a map and then plugging.
`universal` gives uniqueness. `natural_left` handles precomposition.
Factoring a further linear map after plugging defines `derive`, giving
target naturality and preservation of identities and composition.
These results concern unary containers. We have not formalized the
multivariate or fixed point results of the paper.

[Calculus](../../Applications/Containers/Calculus.lean) specializes the
rules to powers X^I, including infinite I. The equivalence
`asDerivative` presents a hole as a chosen index and a function on its
complement. `fill` executes the universal plug. To obtain invertible
rules we also decompose positions, as in
[§6](https://people.cs.nott.ac.uk/psztxa/publ/jpartial.pdf#page=19).

* A product has positions I ⊕ J. The chosen summand determines which
  factor has a hole. The other factor stays intact.
* Substitution has positions I × J. At the chosen outer index, keep
  an inner hole. At every other index, keep a whole inner function.
  `fill_chain` plugs the inner hole first and then the outer one.

[ShapeContainer](../../Applications/Parallel/ShapeContainer.lean)
identifies the remaining leaves after erasure with that complement.
`diagonal` converts directly between a homogeneous cut and a hole.
`join_chain` reads the nested plug through the address equivalence
`nested`. The independent direct calculation gives the same value at
every leaf by `agree`, including when different leaves carry equal values.
Run `lake build Examples.ContainerDerivative` for these checks.

Keep the linear interface for reasoning about arbitrary changes of
shape that preserve all positions. For a fixed traversal, prefer the
direct dissection. It already accepts two label types and computes by
recursion. The container comparison additionally needs the address
equivalence and conversion between functions and tree data. Recovering
heterogeneous traversal requires a choice of order, a split of the
complement into earlier and later leaves, and an enumeration for stepping.
The product tree supplies left-to-right order and substitution orders
pairs lexicographically. A general position bijection can reverse it.

### Ordered holes

In a pair containing (7, 7), removing the right leaf first leaves only
the left leaf available. Removing the left first gives the same empty
payload and a different history. Fill the holes with (3, 5) in removal
order and the two results are (5, 3) and (3, 5).

[Holes](../../Applications/Parallel/Holes.lean) makes this distinction
by removing each chosen leaf from the next shape. `keep` embeds the
remaining positions back into the original shape. Thus `distinct` proves
that the list of original addresses has the requested length without
duplicates. Conversely, `unique_marks` gives exactly one removal history
for every such list. The equivalence `marked` trades a context and its fillers for
the marked positions and the full data. At order zero the context is the
data itself. At one, `single` and `fill_single` recover the homogeneous
dissection and its plugging operation.

[The product rule](../../Applications/Parallel/HoleProduct.lean) gives
one Boolean per removal. Even when the word repeats a letter,
`partition_positions` identifies each Boolean with the side of that
original address. The two smaller contexts retain the order within their
own sides. The inverse consumes them in the order given by the colors.
Using fillers as the word, `fill_partition` reconstructs the same product
from the two subwords.

For d leaves, n holes and a finite alphabet of size a, there are
d × (d−1) × … × (d−n+1) choices of addresses and a^(d−n) ways to label the
rest when n ≤ d. There are no choices for n > d.
[Counting](../../Applications/Parallel/HoleCounting.lean) evaluates
the n-th formal derivative of X^d in any commutative semiring and computes
the product count as a sum over shuffles in the naturals.
[ShapeJets](../../Examples/ShapeJets.lean) identifies the real cast of
this count with the existing shuffle of monomial jets. Run
`lake build Examples.ShapeJets`. Dividing by n! over the reals would
forget the ordering multiplicity and yield the Taylor coefficient.

A product coloring records a side for each removal. Coherence under
regrouping products is a [separate question](https://github.com/VladimirMarko/conaled/issues/874).

### What weights a hole?

At a fixed input x, save every coordinate except i. Plugging a vector
into this context is affine. Its derivative inserts a direction at i
and zero at every other coordinate, regardless of the saved vectors.
[HoleSensitivity](../../Applications/AD/HoleSensitivity.lean) certifies
the actual container plug as a `DMap`. The theorem `cut` recovers this
derivative for a homogeneous dissection read at its leaf addresses.

Let I be finite and E, F real normed spaces. For a certified consumer
f from (I → E) to F, write gᵢ for its restriction to the hole at i in x.
Then `decompose` proves the Fréchet derivative equation

    Df(x) v = ∑ i, Dgᵢ(xᵢ) vᵢ.

Each gᵢ uses the same x. Plugging its old value restores x, so each
term uses the same linearization of f. The proof resolves v into the
sum of the coordinate injections. Differentiability of f is essential.
Knowing the coordinate derivatives alone would not justify this step.

The [mode equations](../../Applications/AD/Modes.lean) give two uses.
`forward_sum` projects an arbitrary seed into each position.
`reverse_sum` sends the same output covector to all the restrictions.
For a shared producer, `shared` adds their responses on the producer's
output directions. This is an equality of results, with no claim that
evaluating the restrictions separately is efficient.

Run `lake build Examples.HoleSensitivity` for the
[checked examples](../../Examples/HoleSensitivity.lean). The operation
(a, b) ↦ a + 3b assigns weights 1 and 3 even when a = b. Multiplication
assigns zero weight to a when b = 0. Feeding the same x to both inputs
of multiplication gives xv + xv in direction v. There are two holes
in all three cases. Counting positions alone cannot give those weights.

### Can a derivative revisit a leaf?

In a second derivative of a function, both directions may enter the
same coordinate. In a second datatype derivative the first leaf is
already gone. The square of one real coordinate makes the distinction
visible. Its second derivative on two unit directions is 2 and there
is no way to remove two distinct leaves.

[RepeatedSensitivity](../../Applications/AD/RepeatedSensitivity.lean)
resolves every direction of an n-linear response into coordinate
injections. Multilinearity expands the response into a sum over all
words from Fin n to the position type. The partition equivalence from
the [higher chain rule](#several-holes-under-substitution) groups these
words by their pattern of equal addresses. This time repeated indices
are allowed to select the very same coordinate.

The injective words correspond to ordered shape contexts with unit labels.
Using unit labels makes each address choice occur once. The theorem
`distinct_iff` says when those terms suffice for **every** tuple of
directions. Each response on a repeated word must vanish. For necessity,
support each direction on the coordinate specified by that word. Every
injective word then gets a zero argument somewhere. Agreement on one
tuple alone could hide cancellation.

The expansion applies to any continuous multilinear map, including
Mathlib's `iteratedFDeriv`. It gives an identity on that operator even
when a derivative defaults to zero. To interpret it as an actual n-th
derivative, supply regularity separately, for example continuous
differentiability through order n in a neighborhood. At order two,
`second` identifies the left side with the library's
[second derivative](../../Applications/AD/SecondOrder.lean).
Run `lake build Examples.RepeatedSensitivity` for the
[checks](../../Examples/RepeatedSensitivity.lean). Mixed multiplication
uses only distinct terms. Squaring requires the missing repeated term.

### Several holes under substitution

A pair of pairs has twelve ordered choices of two distinct leaves.
Four visit the same inner pair twice. Eight visit different pairs.
For three visits, the pattern A, B, A illustrates why a chain rule
needs more information than a product coloring.

Group the indices of the visits by outer address. Mathlib’s
[ordered partitions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ContDiff/FaaDiBruno.lean#L96-L113)
order blocks by **last** visit. Thus B gets block zero with index 1,
and A gets block one with indices 0 and 2. The two indices within A
retain their original order. Prepending a visit either creates a new
first block or extends an existing block without changing its rank.
[Blocks.classify](../../Applications/Containers/Blocks.lean) uses this
recursion to prove that a word uniquely determines a partition whose
blocks have distinct labels.

[Higher](../../Applications/Containers/Higher.lean) represents n holes
by an injection from Fin n and data on its complement.
[Composition](../../Applications/Containers/Composition.lean) applies
classification to the first projection of an injection into I × J.
Distinctness of pairs gives an injection into J within each block.
For a remaining pair, its outer index either has a whole untouched
inner function or a block with a remaining inner label. This accounts
for every sibling, even with an empty alphabet. The equivalence
`compose` keeps these data and `fill_compose` routes fillers by
the increasing embedding of each block.

[HigherChain](../../Applications/Parallel/HigherChain.lean) transports
the equivalence to fixed shapes via `frame` and the address equivalence
for substitution. Its `fill_chain` gives the resulting `Shape.join`
equation. With B on the left and A on the right, filling A, B, A with
1, 2, 3 yields ((7, 2), (1, 3)) when the first leaf of B already held 7.

Counting gives a sum over partitions. Each term multiplies the outer
context count at the number of blocks by the inner context counts at
the sizes of the blocks. For finite labels this gives the monomial
Faà di Bruno formula at natural inputs in a commutative semiring.
[ShapeComposition](../../Examples/ShapeComposition.lean) proves that
the two real polynomials agree at infinitely many alphabet sizes.
Consequently the monomial jet identity holds at every real argument.
Run `lake build Examples.ShapeComposition` to check the formula and the
examples. Arbitrary smooth functions and nonuniform substitution would
require separate arguments.

### Which reference changed?

The [proof selection trial](https://github.com/VladimirMarko/conaled/issues/1040)
can distinguish interchangeable witnesses. Two different questions arise
even for the simpler binding signature used here.

1. Where did an output occurrence come from?
   [Occurrences](../../SquareKit/DependentTheoryMaps/Occurrences.lean) represents
   an index by skipping list heads until selecting one with the requested
   variable and label. The equivalence `substitution` splits this index
   into a source site and an index within its image, inheriting the label
   at the source site when the image is a variable. In the two-by-two
   example the third equal output is the first use at the second site.
   Empty images contribute no choices.
2. What may change at a specified syntax path?
   [Site](../../SquareKit/DependentTheoryMaps/Site.lean) selects a child at each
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

The [executable selector](scoped-editing.md) now computes the path
and proves its exact position even for a singleton variable type.
It also enumerates destinations after substitution. Path uniqueness,
validating the parser and retyping a dependent body remain separate
questions. Keep the independent reader and proof selection checks.
