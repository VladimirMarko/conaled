# Interpreting Flat and based identity induction in a crisp context

This first [#803](https://github.com/VladimirMarko/conaled/issues/803)
consumer uses the [smooth cubical model](myers-smooth-model.md).
Source names refer to the [curated 876 archive](../history/myers/recovery.md)
under `src/Orbifolds`. The five selected files agree with 759 according
to the [source comparison](https://github.com/VladimirMarko/conaled/issues/806#issuecomment-7676796341).
The external checks and the limited Agda replay have their own scope.
The Lean construction uses classical choices in the external model.

## Judgments and interpretation

Fix a local display p over δK with u-small fibers in ambient u+1.
A valuation over σ from L to K and ρ from X to δL assigns crisp
variables maps from δL and ordinary variables maps from X, over the
indicated base. The [term language](../../SquareKit/Internal/Cubical/SmoothFlatSource.lean)
uses three types A, Flat A and Flat (Flat A). Variables in each zone
can have any of these types. Weakening precomposes with ρ. A box in
the ordinary zone factors through weakening a crisp box. Even a free
ordinary variable at Flat A cannot be the argument. Erasure retains
its zone and forgets weakening, so this test also covers hidden weakenings.

| Source | Admitted judgment | Lean result and direction |
|---|---|---|
| Crisp.agda | Box, counit, duplicate in these three types | `Expr.eval` gives maps over the base. `counit_box`, `counit_boxFlat` and `duplicate_box` compute on arbitrary crisp terms. `subst_id`, `subst_comp` and `eval_subst` compare simultaneous typed substitution with valuation. |
| CrispFlat.agda, CrispFlatInduction and CrispFlatComputation | A point square, classified motive and branch over the leaf | [`Crisp.present_arguments` and `specialize`](../../SquareKit/Internal/Cubical/SmoothCrispLine.lean) give maps into the fixed parameter spaces. `Application.value` identifies the section in decoder coordinates and `computation_eq` reads the separate computation line there. The two rules live at u+1. |
| crisp-duplicate-eta and its box path | At a crisp Flat variable compare duplicate of its ordinary value with its box | [`etaMotive` and `reflexivity`](../../SquareKit/Internal/Cubical/SmoothFlatDuplicate.lean) form the varying path and branch. `Flat.etaArguments` classifies them. `Expr.eta_ends` and `eta_box` read the path and its stronger semantic computation. No new source conversion follows. |
| duplicate-counit, counit-duplicate and flat-idempotent-equivalence | Ordinary outer match and the two inverse paths | `Flat.idempotence` extends the supplied inner path along outer leaves. `Flat.idempotent` gives the internal equivalence from Flat (Flat A) to Flat A representing counit, with duplicate as the inverse in the vertical comparison. `Expr.duplicateCounit_box` recovers the chosen inner path. The opposite recovery restricts to reflexivity. |

The [client](../../Examples/SmoothFlatSource.lean) first substitutes a
weakened box for the outer variable, then a box for the inner variable.
It checks the resulting recovery line and supplies a valuation over
the generic point without assuming a global element of A. All three
path operations commute with expression substitution and changes of both zones.
`Expr.eval_pre` handles a crisp map k and an ordinary map f over δk.
`change_twice` checks the outer recovery on the composite, keeping the fixed
presentation. Fresh classification need not preserve chosen fillers.

## Discreteness under a change of type presentation

For `CrispFlat.agda`, [restrict the application](../../SquareKit/Internal/Cubical/SmoothCrispApplication.lean)
over a pullback of the type at points and a pullback of the motive
over the induced action on Flat. Paste the original argument square
with the type square. Pull the branch along the leaf by naturality
of the unit. Lift the induction result through the motive square.
Both the result in decoder coordinates and the separate computation
line use the pasted argument maps. Identity recovers the term.
Two changes agree with the composite on the term and the branch.

For `flat-is-discrete`, [project the evidence](../../SquareKit/Internal/Cubical/SmoothFlatDiscrete.lean)
from the same idempotence equivalence. Under a crisp pullback the
function is the pulled outer counit. The inverse is duplicate by
naturality. The two endpoint equations for duplicate and box give
a cartesian change of the path motive. The changed branch is
reflexivity by uniqueness in that pullback.

[The client](../../Examples/SmoothFlatDiscrete.lean) checks the
restricted proof over the transpose of the pulled counit. On boxes
the left recovery gives the changed induction result in the new
motive and the right recovery gives a constant line. The separate
computation term reads as a constant line at the classified
reflexivity branch. This does not impose a judgmental computation
rule on the source or identify newly chosen extensions.

## Ordinary Flat elimination at independent levels

In `Crisp.agda`, `flat-elim` allows the level of the dependent motive
to differ from the level of the crisp type. For bounds u and v use
ambient max (u+1) (v+1). Flat retains the u bound. For the motive
use the raised level-v local decoder. Its code object has operations
over the raised terminal object. The
[terminal square](../../SquareKit/Internal/Cubical/SmoothWideElimination.lean)
pulls these operations back to the ambient terminal object, keeping
the code object fixed. This supplies one rule before choosing the
motive or branch.

[Classify the motive](../../SquareKit/Internal/Cubical/SmoothWideMotive.lean)
with its v bound. Given a branch over the box map, apply the rule
and lift the result through the classifying square. The two
projections identify the section and recover the decoder result.
On a box this section computes to the supplied branch. For changed
displays, use the induced classification and pull back the branch.
The same rule compares the section, branch and decoder result along
successive changes.

[The tests](../../Examples/SmoothWideElimination.lean) specialize
(u,v) to (0,1) and (1,0) and check two changes with arbitrary
pullback squares. This is a semantic rule for open families and
branches. It does not classify fresh motives compatibly by arbitrary
independent choices or give a general syntax for level expressions.

## Ordinary parameters of Flat elimination

[Pull the input and display](../../SquareKit/Internal/Cubical/SmoothParameterElimination.lean)
to any ordinary context over the crisp base. The motive on this
display and the branch on this input may depend on the entire
context. Apply the universal rule to their classified maps.
The two projections of the classifying square recover a section
whose application to a box computes strictly to the branch
at the supplied argument.

[Change the ordinary context](../../SquareKit/Internal/Cubical/SmoothParameterChange.lean)
and pull the motive along the induced display map. The induced
input map commutes with boxing, so the original branch lifts.
Naturality of the universal rule compares the fresh result in
decoder coordinates. The classifying square then gives equality
in the original family, also after application to a free argument.
Successive and direct changes agree on the section, the branch
and the decoder result.

[The Flat client](../../Examples/SmoothParameterElimination.lean)
uses independent domain and motive bounds in the common ambient
universe. This gives the semantic application of `flat-elim`
over ordinary parameters. Typed substitution for general dependent
source contexts remains open.

## Flat on crisp maps

A map x of displays over δs is available before ordinary weakening.
The [Flat laws](../../SquareKit/Internal/Cubical/SmoothFlatLaws.lean)
work in ambient u, with both displays over crisp bases. For types of
different fiber sizes in a common ambient universe the proofs need no
equality of their bounds. This does not supply a change of ambient
universe.

| Crisp.agda | Judgment | Model computation |
|---|---|---|
| flat-map | Apply to a Flat term in either zone | `Expr.mapValue` lies over the composite parameter. `map_box` gives the box of the composite. `map_subst` and `map_pre` cover syntax and both zones of the valuation. |
| flat-map-id, flat-map-compose | Identity and successive crisp maps | `onMap_id` and `onMap_comp` follow from relabeling. |
| counit-natural | Counit after mapping to mapping after counit | `Expr.naturality_ends` reads the reversed local extension. `naturality_box` is reflexivity. `naturality_subst` and `naturality_pre` restrict the same line. |
| map-counit-duplicate, duplicate-associative | Map counit after duplicate, compare duplicating twice with mapping duplicate after duplicate | `map_counit_duplicate` uses the triangle at the point. `duplicate_associative` and `duplicate_natural` use naturality of the unit there. |

The strict equalities give constant paths in this model. The source
laws remain paths. The [client](../../Examples/SmoothFlatLaws.lean)
substitutes a box before mapping twice, checks the naturality branch
at the generic point and applies the second counit law to an ordinary
variable. The map is a semantic parameter. The term grammar still
has three types.

## Substituting crisp functions and mapped terms

[Mapped terms](../../SquareKit/Internal/Cubical/SmoothMapWord.lean)
give each vertex its own three types and two zones. Arrows are crisp
functions between the underlying types. An application acts either
on the underlying argument or under Flat. A substitution uses a functor
on the vertices and arrows, and replaces each variable by a term at
the resulting vertex, in its original zone. These images can include
further mapped terms.

[Interpret the arrows](../../SquareKit/Internal/Cubical/SmoothMapTerm.lean)
over δK before supplying the ordinary context. Term substitution
precomposes the interpreting functor and evaluates the images of
variables. The original expressions embed with the same substitutions
and interpretations at each vertex.

[Composition](../../SquareKit/Internal/Cubical/SmoothMapLaw.lean) compares
mapping a composite with two successive applications. The constant
line uses the equality of these evaluations. Counit naturality uses
the chosen extension above. Both lines survive joint substitution
with the induced interpretation. The ordinary and crisp coordinates
can also change along a commuting square. This uses fixed displays
and operations throughout, without comparing fresh choices of exit
or naturality across different presentations.

[The example](../../Examples/SmoothMapTerm.lean) uses Mathlib's free
category on typed function variables. Replace f and g by composites,
and map the free ordinary input by another variable. Next send both
extra loops to identities and supply a weakened box. The entire
naturality line computes to reflexivity there. The composition test
keeps the fiber bounds 0, 2 and 1 in ambient 3.

## Changing the diagram of crisp functions

A [change of diagram](../../SquareKit/Internal/Cubical/SmoothMapPull.lean)
over a crisp map takes a pullback at each vertex and a commuting
square for each arrow. The original valuation lives over the
composite base map. At each vertex the type square and its first
and second Flat images give unique lifts of values in both zones.
Lifting respects identity and pasting.

[Each constructor](../../SquareKit/Internal/Cubical/SmoothMapConstructors.lean)
computes in the new diagram. The function applications use the
new arrows. Both counits use the evaluations pulled from the
original diagram. Their leaf equations still hold. This construction
does not compare independently chosen evaluations.

[Lift counit naturality](../../SquareKit/Internal/Cubical/SmoothMapPullLaws.lean)
through the target square. The two projections determine the entire
line. They give computation on boxes, weakening and agreement with
substitution of words and terms and with changes of both zones.
The line over a composite change projects to the line over the first
change. The [client](../../Examples/SmoothMapPull.lean) replaces
a free input by a weakened box. It also changes a composite word
and its input while retaining the separate fiber bounds 0, 2 and 1
in ambient 3. The commuting square for Flat works at any ambient
level.

## Strict substitution in the counit

The counit in an expression at a local display folds trees there.
The counit at a type name first reads the argument through the
classifying square and folds at the universal family. Agreement on
leaves alone would leave the value on an ordinary variable open.

[Relabel the evaluation derivation](../../SquareKit/Internal/Cubical/SmoothFoldPull.lean)
using the pullback of the target operations. The patch case maps
the whole descent datum. The inverse case uses preservation of the
chosen inverse patch. For homogeneous composition the projected box
has the mapped cap and tube, so projecting the chosen composition
gives the required finish. Uniqueness of evaluation now compares
the two folds on every good tree.

[Specialize to the counit](../../SquareKit/Internal/Cubical/SmoothNamedCounit.lean)
using naturality of the point evaluation at the leaves.
`Types.classified_operations` recovers composition and patching
through the universal family. Thus the named counit on an ordinary
argument agrees strictly with projecting the local result.
The [examples](../../Examples/SmoothNamedCounit.lean) substitute
Flat at the outer counit used for discreteness and Path at the
evaluation used by comparison-counit. They also recover the point
evaluation after both endpoint changes. This comparison depends on
the classifier recovering the specified operations.

## The uniform Flat–Path input

`CrispIdentityFromFlatPaths.FlatPathEquivalences` binds a crisp code
A and then two crisp elements x and y. It asks for an equivalence
from Flat of the path type to the path type of the two boxes.
The [curried rule](../../SquareKit/Internal/Cubical/SmoothExchangeSource.lean)
uses three dependent products in that order. The context after x
is the point family of the decoder. After y it is the pullback of
that family against itself. `Pair.arguments_eq` reads the code and
both endpoint coordinates. `Pair.endpoints_small` keeps both inner
products u-small. The complete rule lives at u+1. `curriedCode`
classifies its lift at u+2.

[Currying](../../SquareKit/Internal/Cubical/SmoothSectionCurry.lean)
compares whole sections in both directions. `Pair.read_unpack` checks
evaluation at an arbitrary generalized element. In the
[closed client](../../Examples/SmoothExchangeSource.lean), `closed_eq`
identifies the unpacking of the actual `SmoothModeCode.exchangeRule`
witness with the currying of `SmoothExchangeTerm.localWitness`.
`atTerms` reads that term at the classified type and two crisp
expressions in an environment. Ordinary variables are unavailable
in either endpoint. `diagonal_arguments` substitutes x for y.
`diagonalRule` uses `exchange_subst` to recover the whole exchange
after identifying the endpoint indices, as well as equality of the
internal terms over the generic pair.

For a map of parameters, present the changed type by a pullback.
`Source.endpoints_pre` derives the endpoint equations from evaluation.
`atChange` gives the restriction of the whole term, including its
fiber contraction, and compares both maps and both inverse homotopies
of the vertical exchange. `Pair.twice` pastes the latter comparisons
along the actual composite path maps. The internal representation
identifies the forward function. These results do not assert strict
equality between a chosen external inverse and every inverse extracted
from internal proof data.

## A loop at the closed witness

The [nerve test](../../Examples/SmoothCrispNerve.lean) starts with
the codiscrete two-element group nerve from
[the model control](../../Examples/SmoothFlatNerve.lean). Raise the
display from ambient level zero to one, preserving the bound zero on
the fibers, the composition and the patching. Classify this very
display, take equal endpoints, and read the closed rule at the resulting
tuple. `represented_output` identifies its represented forward map.

Box the generator and apply this map. Postcompose the resulting line
with the inverse tree isomorphism and lower it to level zero.
`observe` compares the entire result with the earlier loop by
computation on the leaf. The earlier exchange and the closed rule can
use different inverses. `recoveries` checks both recovery lines of
the chosen rule on this input and its image.

At the point, the interval values identify the native loop. Naturality
determines its values also at every restriction of a cube.
`observes_generator` gives such a loop. `separated` excludes a based
null homotopy for any native loop with these observations by the
earlier retraction proof.

A smooth line of loops would give a square at the point. `readSquare`
evaluates both interval coordinates before lowering. `Surface.line`
uses cube naturality to construct a term in the native path family
over the interval. Its two endpoint restrictions would contradict
the same retraction. Thus `no_line` excludes a smooth line from
any path evaluating to the constant line at the boxed basepoint
to the actual raised output.

## Based crisp identity induction

Fix a small local display A over δK as above, with a crisp point x.
Pull A back along δΓA → δK to a display q. In this extension, use the
weakened x and evaluation as endpoints. Write R for the display of
paths in q between these two sections. A branch motive is a u-small
local display on δΓ of the total space of R. These are precisely the
parameters used by the [based client](../../Examples/SmoothRecenter.lean)
at a fixed presentation. In particular the branch may depend on
the actual path. The variable endpoint and path are crisp.

The following interpretations concern
`CrispIdentityFromFlatPaths.Construction`. The
[ordinary matches](../../SquareKit/Internal/Cubical/SmoothSingletonMatch.lean)
use the local decoder in ambient u+1. For a classified extension,
its unit square compares decoded displays. The code restricts by
composition and the chosen composition and patching operations pull
back to the original ones.

| Source | Inputs and direction | Lean observation |
|---|---|---|
| Code | Over the box of y use Flat R. Extend to ordinary v in Flat A. For the first match run this with a generic crisp x and extend along the first box. | `match_arguments`, `match_code` and `outer_code`. The client `both_arguments` pastes the two squares. |
| fiber-equivalence | From Code (box x) v to the path from box x to v | `match_target` checks the displayed path and both endpoints. [`extend_inverse`](../../SquareKit/Internal/Cubical/SmoothInverseExtension.lean) extends both maps and both homotopies. `match_inverse` recovers them on the leaf. `closed_action` identifies the represented function of the supplied branch with the application of the closed rule. |
| Total, point and total-equivalence | Compose the extended display with Flat A. At y := x take the box of the constant path. | `diagonal` and `boxed_point` locate the point before using the equivalence. `Recenter.of_fiber` uses `VerticalInverse.total` over δK. |
| contraction, from-point and from-point-refl | Pull the singleton contraction back along the equivalence and recenter at the chosen point | [`singleton_contraction`, `retract`, `from_point` and `from_point_refl`](../../SquareKit/Internal/Cubical/SmoothRecenter.lean) use reversal to identify the two orientations of the singleton. Comparing lifts with common end joins the two starts. Contractibility gives a square over the fixed parameter to the constant loop with both endpoints fixed. |
| Family | A branch over δΓ of the total space of R extends over Total | `inner_lifting` composes the path leaf with the pullback of the endpoint leaf. `match_family` recovers both operations. |
| eliminate and eliminate-refl | Transport the datum over the diagonal to a section over the full branch. The computation path runs from that section on the diagonal to the datum. | `transport_loop` varies transport over the square, then compares with transport along reflexivity. `Induction.read` pulls the section and computation line back to the original motive. `based_induction` accepts a fiberwise inverse with no reflexivity condition. `generic` supplies the actual #802 exchange. |

The loop client permits any loop in the singleton. No comparison at
reflexivity is an input. `Induction.restrict` compares the actual lift
with transport after precomposition. `compute` and `twice` restrict
the fixed computation path. These calculations do not identify separate
choices of classifiers or extensions.

## Reconstruction at a fixed first endpoint

The section `CrispIdentity.Theory` constructs a new equivalence. In the
same ambient u+1 with u-small fibers, let i include the two leaves of
Family into Total. Write z for the diagonal substitution into the branch.
[`BasedInduction z`](../../SquareKit/Internal/Cubical/SmoothBasedComparison.lean)
asks for elimination into any small local motive and a vertical path
from its value at z to the datum. The preceding based construction
provides this rule. Extending a section on the branch along i gives
the analogous rule at zi. Applying the rule to a path display compares
two maps when their restrictions are joined.

| Source | Direction and hypotheses | Lean observation |
|---|---|---|
| box-path and decode | Apply based induction to the path family from box x to the moving endpoint with the constant path as datum. Extend along i. | `Recenter.comparison` gives the branch, the extension equation and propositional computation. |
| code-refl, encode and encode-refl | From a path to a code, starting at the box of reflexivity | `Recenter.codeLift` follows the universal path using the chosen composition. `encode` reads the reverse lift on the constant path. |
| encode-decode and decode-encode | Compare the composites with identities at the distinguished points first | `BasedInduction.recover` applies the path motive. `inverse` uses it in both directions, with `Recenter.path_induction` on the singleton. The resulting vertical inverse retains both paths. |
| code≃identity and flat-identity-equivalence | At the fixed first box the second endpoint is ordinary. Restrict it to a box. | [`Decoded` and `Decoded.restrict`](../../SquareKit/Internal/Cubical/SmoothBasedDecode.lean) retain transport and compare both maps and both homotopies. [`at_pair`](../../SquareKit/Internal/Cubical/SmoothFlatPreservation.lean) restricts again to any specified second section. The client `represents_at_pair` represents the resulting function internally. |
| comparison-refl and comparison-counit | At the variable crisp endpoint compare decode of boxed reflexivity with reflexivity, then counit after decode with counit of the path | `Decoded.refl` pulls the computation path through the target square. `Decoded.counit` uses the based path motive for all ordinary Flat paths. No strict leaf computation for the reconstructed counit comparison is assumed. |
| comparison-natural | For f over the crisp base, compare applying Flat f to the decoded path with decoding after Flat of the path action of f | [`generic_natural`](../../SquareKit/Internal/Cubical/SmoothComparisonNatural.lean) derives the map of generic endpoint contexts. `ReflexiveComparison.natural` uses both computation paths over the marked substitution. The resulting path has the whole source display as domain. |
| flat-homotopy, flat-equivalence and flat-preserves-isEquiv | Lift the supplied homotopy on the generic leaf and extend to all ordinary Flat elements | `homotopy` uses `boxPath` from the recovered comparison. `preserve` lifts the given inverse and both specified laws. `preserve_internal` reads an internal equivalence and represents Flat of its actual function. |

The [client](../../Examples/SmoothBasedDecode.lean) uses the #802 input
via `SmoothRecenter.exchange`. The new comparison is constructed by
induction. It carries no equality with that input. The naturality proof
also permits separate choices at source and target. At the generic
endpoint it concerns ordinary Flat paths, including paths away from
the generating leaves.

## Two ordinary endpoints and coherence on crisp pairs

Keep the same small local display over δK. For the ordinary comparison
work over the pullback of Flat A against itself. Its first projection
is a family of second arguments with the diagonal as section. A path
in that family from the section to the variable is exactly a path
from the first argument to the second. `pair_change` gives the
isomorphism over the identity and computes its action by the second
projection. This lets the based transport proof run with an ordinary
first argument.

| Source | Admitted judgment | Semantic construction and observation |
|---|---|---|
| Code and code-refl | The first branch has a generic crisp x. Its second argument can be any ordinary v. | [`diag_box` and `diag_code`](../../SquareKit/Internal/Cubical/SmoothOrdinaryCode.lean) compare the diagonal with the first branch and extend its code for reflexivity. Restriction recovers boxed reflexivity in the chosen Code coordinates. |
| encode, decode and both recoveries | For arbitrary ordinary u and v, decode maps Code u v to paths, and encode transports code-refl along a path. | `Composition.transport_change` and `Recenter.codeLift_change` compare the transport result using the recovered composition. [`both_decode`](../../SquareKit/Internal/Cubical/SmoothOrdinaryDecode.lean) extends decode and both inverse homotopies with this prescribed inverse. The [ordinary client](../../Examples/SmoothOrdinaryDecode.lean) pastes the two restrictions to the recovered equivalence at the generic crisp pair. |
| encode-refl and decode-refl | Computation by paths at the ordinary diagonal | `Recenter.encode` reverses the lift on reflexivity. `both_beta` extends a specified based computation and compares the whole line on the first leaf. |
| comparison-counit | On two crisp sections, apply counit to the decoded path or take counit of the Flat path. | [`Evaluation.pull` and `counit_change`](../../SquareKit/Internal/Cubical/SmoothCohereChange.lean) pull the chosen counits and the comparison line through the endpoint squares. `pair_counit` reads this at the same function returned by `at_pair`. |
| comparison-natural | Given f over the base, compare decoding before or after the action of f on paths. | [`natural_change`](../../SquareKit/Internal/Cubical/SmoothNaturalChange.lean) pulls a specified naturality line along a commuting square. The [client](../../Examples/SmoothCohereChange.lean) derives the square at the two sections and their images. `pair_natural` uses the recovered functions on both sides. |

Here the two constructions have different parameters. The ordinary
client starts with a generic first leaf and its based comparison.
The coherence client starts with a specified crisp first point and
substitutes the second section in its generic comparison. Both changes
use fixed choices. `pull_join_paste` proves uniqueness of successive
restriction against direct restriction. `successive` checks the two
composite maps for the counit line. A new local choice of counit need
only be related by a path.

## A uniform rule on crisp triples

For a small local display in ambient u+1, take its points at the
distinguished stage. Over a first point x, form the context of a second
point y and a vertical path from x to y. The diagonal sends x to
(x, x, refl). [Crisp.Triple](../../SquareKit/Internal/Cubical/SmoothCrispTriple.lean)
proves that the whole projection admits filling and retains the input
smallness bound u. A cartesian change of display induces cartesian
changes of the endpoint and path contexts preserving this diagonal.

The arguments of the rule occur at different stages of the construction.

1. With x fixed and y moving, [Marked.present](../../SquareKit/Internal/Cubical/SmoothUniformJ.lean)
   uses the inverse for the modeled exchange to recenter the singleton
   at boxed reflexivity. [Presentation.pull](../../SquareKit/Internal/Cubical/SmoothRecenterChange.lean)
   carries the contraction path and its square through a filled parameter
   extension. The [parameter client](../../Examples/SmoothCrispTriple.lean)
   uses the classified exchange and checks both projections.
2. Bind a motive P over all triples by taking points of a dependent
   product. [argumentEquiv](../../SquareKit/Internal/Cubical/SmoothDiagonalRule.lean)
   identifies generalized arguments with maps over a pullback.
   [Diagonal.bind](../../SquareKit/Internal/Cubical/SmoothDiagonalTransport.lean)
   pulls the presentation through this parameter and extends P into
   the local universe using the inner lifting property.
3. Bind the datum z over x at P(x, x, refl) by a second product.
   Pull the extension through this parameter and transport z along
   the contraction. Reading the result at the inner map gives a
   section over P. The vertical square gives a line from its diagonal
   restriction to z.

[Identity.generic and Triple.specialize](../../SquareKit/Internal/Cubical/SmoothUniformJ.lean)
give existence at the local decoder and application of a fixed rule
under a cartesian change of type. For arbitrary P and compatible z on
the new contexts, the application recovers both arguments and reads
the section and its entire computation line by restriction. This is
an uncurried semantic judgment. The motive parameter ranges over codes
and carries no claim of smallness at u.

## Curried induction and computation

The two fields of CrispIdentityInduction in CrispIdentity.agda use
different lists of arguments. The computation type mentions the
particular induction term applied on the diagonal.

* **Motive.** For cartesian presentations of x, y and the path,
  [`motiveEquiv`](../../SquareKit/Internal/Cubical/SmoothIdentityProducts.lean)
  converts a point of the bundled motive product into an ordinary
  generalized element of the nested product over the constant context.
  Both presentations read to the same map to the universe.
  `motive_at` reads the nested argument at the very parameter and
  pullbacks used in an application, recovering its restricted family.
  `motive_pre` compares the conversions after restriction through
  commuting maps of the three squares. The underlying
  [product equivalence](../../SquareKit/Internal/Cubical/SmoothNestedArgument.lean)
  also works over ordinary parameters.
* **crisp-J.** After the type, motive and datum,
  [`Diagonal.split`](../../SquareKit/Internal/Cubical/SmoothSplitTriple.lean)
  separates the last two binders by factoring the pulled projection
  through the second endpoint. [`Solution.induction`](../../SquareKit/Internal/Cubical/SmoothSolution.lean)
  curries the chosen section over the six binders A, P, d, x, y, p.
  Applying the two successive blocks at any generalized argument
  recovers the chosen value in the decoder.
* **crisp-J-refl.** `Solution.along` uses that section on the
  diagonal and the given datum as endpoints. `Solution.reflection`
  curries a section of this path display over A, P, d, x.
  `Solution.beta_at` reads the entire chosen line after application.
  [`applySix_curry` and `applyFour_curry`](../../SquareKit/Internal/Cubical/SmoothApplyNested.lean)
  supply the two evaluation laws.

The [decoder and change clients](../../Examples/SmoothIdentityProducts.lean)
use the rule from the preceding construction. For each such rule,
the two closed products have local operations in ambient u+1. The
datum parameter and the two inner products over the remaining
arguments have u-small fibers. A cartesian change of display yields
maps independent of the choice of motive and datum. For every
compatible application, [`Diagonal.Evaluates`](../../SquareKit/Internal/Cubical/SmoothIdentityProducts.lean)
retains the parameter, both squares, the diagonal equation, the
recovered arguments and both evaluation equations. The motive binder
uses the bundled representation with the conversion above. No
judgmental equality of these presentations is asserted.

## Box-path at a fixed rule

Start with the same u-small local display over δK as in the ordinary
comparison. The generic first point and moving second point give a
marked path context. [`Triple.fromRule`](../../SquareKit/Internal/Cubical/SmoothFixedDecode.lean)
pulls a specified rule through the type change, with the endpoint and
path squares fixed before any motive. `fromRule_paths` identifies the
path argument map with the map induced by those endpoint squares.
The [`at_type` client](../../Examples/SmoothFixedDecode.lean)
uses the small display's classification and `Identity.generic`.

For a small local target q, a family of base points P and a compatible
datum z, [`AtType.run`](../../SquareKit/Internal/Cubical/SmoothRuleInstance.lean)
applies the same rule at the classifying code of q composed with P.
It pulls the section and the vertical line back through the classifying
square. The instance records the parameter maps, their squares and the
equations recovering both outputs. For a split path projection,
`Instance.curried` expresses the same equations by applying the six
and four arguments. `AtType.based` uses this construction at the
identity base map to discharge based elimination for the subsequent
inverse laws.

[`Marked.box_path`](../../SquareKit/Internal/Cubical/SmoothBoxPath.lean)
uses the singleton of paths starting at box x. The motive evaluates
this display at the second box. The datum is the constant path at
box x. Thus the value gives box-path on crisp paths and the vertical
line is its computation at reflexivity. The construction retains the
coordinates of the chosen Code match. [`reconstruct_with`](../../SquareKit/Internal/Cubical/SmoothBasedDecode.lean)
extends this specific value. [`comparison_with`](../../SquareKit/Internal/Cubical/SmoothBasedComparison.lean)
uses its computation to establish the two inverse laws with transport
as inverse. The ordinary client extends the very same line through
the outer match. Its restriction along the first box equals the
original computation mapped into the ordinary path family. The
comparison identifies the second endpoint map with `Flat.change` and
the action on represented lines with postcomposition.

Here `restrict_paste` compares the entire instance after two further
changes with a single restriction. The classifying square of the
target stays fixed. [`pull_branch`](../../Examples/SmoothFixedDecode.lean)
checks the parameter, value and line of the box-path branch.
Comparing with another presentation of Code or of the target path
family needs the corresponding change of coordinates.

## Recovery at the fixed decoder

In the two inverse proofs in `CrispIdentity.agda`, the same two
computations occur in opposite orders. Write B for the box-path
computation and T for [the reverse of the chosen transport line at
reflexivity](../../SquareKit/Internal/Cubical/SmoothEncodeBoxPath.lean).
Both are vertical there. T goes from encode at reflexivity to the
code of reflexivity. A [composition square](../../SquareKit/Internal/Cubical/SmoothPathComposite.lean)
takes the first path up the left edge and the second down the right,
with constant top at their joint. Its bottom edge is the composite.
The model retains a filler with these faces. No uniqueness of fillers
or strict preservation of a separately chosen composition is claimed.

* For `encode-box-path`, map B by encode and then follow T.
  [Path-valued crisp induction](../../SquareKit/Internal/Cubical/SmoothPathResult.lean)
  at the same rule as box-path uses that composite as its datum.
  The beta line lives in the path display and computes to the
  composite. Lifting through the Code match extends the result to
  `encode-decode`.
* For `decode-encode`, map T by decode and then follow B.
  [Ordinary path induction](../../SquareKit/Internal/Cubical/SmoothDecodeEncode.lean)
  over the singleton starts at the given reflexivity point. The
  induced section gives the other recovery and its induction witness
  retains the computation at that point.

[`Marked.recover`](../../SquareKit/Internal/Cubical/SmoothFixedRecovery.lean)
records the two proofs at one decoder with the original transport.
The [ordinary comparison](../../Examples/SmoothFixedRecovery.lean)
extends these choices through the first match. Restricting its left
recovery to the boxed path gives the crisp induction line mapped into
ordinary Code. Restricting the right recovery at the first box gives
the ordinary induction line mapped into the path family. These are
equalities of entire lines.

## Counit and naturality at the fixed decoder

At the second box the ordinary path family is presented by a pullback.
[`Marked.restricted`](../../SquareKit/Internal/Cubical/SmoothRestrictedBranch.lean)
pulls the chosen box-path computation through that square. The
resulting line H lies in the family of paths between boxes. It maps
back to the entire original computation. Both endpoint identities
use the same restricted decoder as the comparison of inverse laws.

The two crisp applications in `CrispIdentity.agda` have the following
interpretations. Each [extension](../../SquareKit/Internal/Cubical/SmoothPathExtension.lean)
uses a path in a small local display as its datum, then extends the
induced line to an ordinary boxed path. Its restriction to the leaf
agrees with that induced line. The computation in the path display
reads back the supplied datum by `PathResult.compute`.

* For [counit-box-path and counit-decode](../../SquareKit/Internal/Cubical/SmoothFixedCounit.lean),
  map H by the action of counit on paths. The extension compares
  counit applied to the decoded path with counit on the boxed path.
* For [box-path-natural and flat-identity-natural](../../SquareKit/Internal/Cubical/SmoothFixedNatural.lean),
  map H by the action of flat-map on paths. Compose with the
  reversed target computation at the image of the first point.
  The extension compares decoding followed by the action of flat-map
  with mapping the boxed path followed by target decoding.

[`Restricted.at_map`](../../SquareKit/Internal/Cubical/SmoothFixedCoherence.lean)
takes a map over a crisp substitution carrying one marked point to
the other. The [client](../../Examples/SmoothFixedCoherence.lean)
uses two specializations of the decoder rule from `Identity.generic`.
A map of types induces a map between the contexts of first points.
The target computation is reindexed along it. The two further maps
on endpoint families are constructed by pullback. Their projection
and endpoint equations identify both actions on paths. This is
naturality in the given map of types. Stability of the whole choice
of Code and rule interpretation under arbitrary type substitutions
remains separate.

## Homotopies at the fixed branch

For `flat-homotopy` in `CrispIdentity.agda`, take a vertical line
from f to g. At the generic point of the domain, [pull the
line](../../SquareKit/Internal/Cubical/SmoothFixedHomotopy.lean)
through the target's first endpoint square along f. In that family
the start is the marked point. [The second endpoint
square](../../SquareKit/Internal/Cubical/SmoothMarkedArgument.lean)
now supplies a path argument z. Projecting its evaluated line through
the two squares recovers the entire supplied line at the generic
point. Evaluate the fixed box-path branch at z and extend over Flat.
The extension goes from flat-map f to flat-map g and its leaf
restriction is the chosen branch in target coordinates.

[`Crisp.Action`](../../SquareKit/Internal/Cubical/SmoothFixedAction.lean)
retains that rule, Code and branch for multiple uses at a given type.
The [client](../../Examples/SmoothFixedAction.lean) obtains the
action from the comparison with both specified recoveries and
the restricted computation used for counit and naturality.

* With a specified vertical inverse, `preserve` maps the forward and
  inverse functions and lifts the supplied left and right homotopies.
  `Acts` identifies each leaf restriction and the original path used
  there.
* For `flat-preserves-isEquiv`, `preserve_isEquiv` takes an internal
  equivalence representing the specified f. It reads inverse data
  from the contractible fibers and represents flat-map f internally.
* For `flat-equivalence`, `preserve_internal` first reads the function.
  `EquivalenceSpace.Represents` identifies the function. The inverse
  and homotopies are exhibited alongside the internal terms. This
  statement does not equate independently chosen inverse witnesses.

## Names through both Code matches

In `CrispIdentityFromFlatPaths.agda`, Code computes in the universe.
Recovery of the decoded operations alone leaves the name unspecified.
[`LocalCode.Restricts`](../../SquareKit/Internal/Cubical/SmoothCodeRestriction.lean)
records the cartesian square and both equations, one for the name and
one for the map into the total space of the decoder. These imply
recovery of composition and patching. A commuting change of bases with
chosen pullbacks induces a unique map between the new total spaces.
It preserves the term equation and respects identity and pasting.

[`Extension.named`](../../SquareKit/Internal/Cubical/SmoothNamedExtension.lean)
extends the supplied name and uses the supplied map on the branch.
[`Flat.NamedCode`](../../SquareKit/Internal/Cubical/SmoothNamedCode.lean)
uses the exact inner name for the outer match. After changing the
crisp context, `first_box` computes with an ordinary second argument,
and `at_boxes` computes at two boxes. The composite restriction also
computes on the total space. For the Flat of the path family,
[`diagonal_decode`](../../Examples/SmoothNamedCode.lean) uses these
extensions for both stages of the decoder. On the boxed diagonal it
recovers the branch code and the image of boxed reflexivity.

`Flat.named_family` gives the single extension for a supplied motive
over the raw path context. For the generic rule the motive is a
parameter. [`Diagonal.binding`](../../SquareKit/Internal/Cubical/SmoothDiagonalTransport.lean)
first pulls the centered presentation through the motive parameter
and extends its name there. Only then does it pull through the datum
parameter. Both changes retain the center path and its cancellation
square. [`Binding.datum_change`](../../SquareKit/Internal/Cubical/SmoothNamedInduction.lean)
compares the maps on terms of the two decoded extensions, using
[`Mixed.FamilyChange` and `leaf_under`](../../SquareKit/Internal/Cubical/SmoothFamilyChange.lean).
`Binding.transport` exhibits a single induction along the resulting
path whose transported value and whole computation line project to
the chosen rule.

The client `diagonal_decode` specializes `Pair.localRule` to the
classified endpoint family. [`Marked.WithExchange`](../../SquareKit/Internal/Cubical/SmoothUniformJ.lean)
retains its restriction on the inner Code, including both recovery
lines. The induced rule then supplies the branch for the reconstructed
comparison. No law identifies this comparison with the initial
exchange. The theorem works at each classified type. It leaves open
how the whole construction varies with the type parameter.

## Substitution in open Code

The ordinary arguments of Code can change along with their crisp type.
[`Crisp.Syntax`](../../SquareKit/Internal/Cubical/SmoothCrispSyntax.lean)
uses type variables and iterated Flat. A context assigns one of these
types to each variable in each zone. The raw expressions distinguish
crisp and ordinary variables, weakening, box and counit. A separate
typing derivation checks the result type and the annotation on counit.
A substitution can change both types and terms. Its variable clauses
must preserve typing in their respective zones. The conversion rules
close the counit computation on a box under congruence and equivalence.
`Conv.subst` preserves these derivations. `Conv.sound` interprets
each derivation as equality of maps.

The [classifier](../../SquareKit/Internal/Cubical/SmoothCrispTypes.lean)
uses the smooth points of the local universe as a single crisp context.
Pull the decoder back along evaluation and classify Flat of this
family once. Every supplied name over a crisp context gives a cartesian
comparison with that family. Precomposition acts on the total map too.
[`FlatCodes`](../../SquareKit/Internal/Cubical/SmoothFlatCodes.lean)
records just the display and its Flat square needed by the evaluator.
The inverse on a fiber reads ordinary Flat arguments. The underlying
value of counit at box computes strictly.

[`HasType.eval_subst` and `eval_pre`](../../SquareKit/Internal/Cubical/SmoothCrispSemantics.lean)
compare substitution with valuation and reindexing. The latter allows
an arbitrary commuting map of two-zone contexts.
[`pair_paste`](../../SquareKit/Internal/Cubical/SmoothCodeArguments.lean)
compares the entire map to the ordinary argument pair, including the
decoded coordinates. [`code_first` and `code_both`](../../SquareKit/Internal/Cubical/SmoothOpenCode.lean)
then compute on this map. The second computation returns the chosen
classification of Flat of the path display. [`read_leaf`](../../SquareKit/Internal/Cubical/SmoothCodeBinder.lean)
recovers any term at these arguments on that display with its same
image in the total space of the universe.

A [fresh variable](../../SquareKit/Internal/Cubical/SmoothCrispScope.lean)
in either zone supports weakening, lifting and instantiation. A crisp
binder [pulls the ordinary context back](../../SquareKit/Internal/Cubical/SmoothCrispBinder.lean)
along the projection from the new crisp context. For an ordinary
body, `Binder.application` identifies evaluation of its curried section
with interpretation after plugging in a typed crisp argument.

The [open example](../../Examples/SmoothOpenCode.lean) starts with
ordinary u,v in Flat A. Put A := Flat B and u := box x for crisp
x in Flat B, keeping an ordinary variable for v. Then put B := Flat C,
x := box c and v := box (box c), for crisp c in Flat C. The composite
substitution agrees with the two successive ones. The same
[code-refl](../../SquareKit/Internal/Cubical/SmoothCodeReflexivity.lean)
lies over both maps and its image is the image of boxed reflexivity.
`convert_then_substitute` tests this section after a counit computation
inside another box followed by the change from B to Flat C.
`from_decoder` obtains the section from `diagonal_decode`.
`constant_body` and `no_box` test a free ordinary variable under the
crisp binder. `carry_code` also checks an ordinary parameter of the
dependent Code family there.

## Ordinary elimination with a varying motive

Take a leaf inclusion i from A to B over W. Suppose i has local
lifting and both B and A are filled over W. For a fixed motive P on B
with values in U, let q over U be a local display. The space of
branches over W consists of sections of q at P restricted along i.
Its projection is filled by dependent product. Pull that projection
back to B and use stability of lifting along filled maps. Extending
the evaluation map gives one section depending on the branch.
[Currying](../../SquareKit/Internal/Cubical/SmoothExtensionRule.lean)
gives the rule, with equality on the entire space of branches.

When U itself is local over the terminal object, do this on the space
of motives with evaluation for P. Again the new projection has
composition. The [first application](../../SquareKit/Internal/Cubical/SmoothMotiveApplication.lean)
represents the supplied motive at the requested pullback. The
[second](../../SquareKit/Internal/Cubical/SmoothRuleApplication.lean)
represents the branch and evaluates the section. `Run.natural`
compares values even when the applications use different pullback
presentations. The parameter equations come from uniqueness of
currying. The comparison uses the same extension rule on both sides.

For [ordinary Flat elimination](../../SquareKit/Internal/Cubical/SmoothFlatElimination.lean)
the raw and reflected projections have the required compositions.
Use the local decoder for q. A motive is a map from the pulled-back
Flat space to its universe, and the branch is a map from the raw
extension into the total space over that motive at box.
`Run.compute` gives strict computation. `specialize` and
`paste_specialize` compare results along one and two changes of crisp
context. These operations provide the semantics before imposing source
syntax on the motives.

For a match *into* the universe use its terminal projection for q.
[Both matches](../../SquareKit/Internal/Cubical/SmoothEliminateCode.lean)
use the same rule on the original type. The inner match pulls it
back to the crisp first endpoint. The outer match takes the ordinary
second endpoint as a parameter, with that inner result as branch.
The [decoder example](../../Examples/SmoothNamedCode.lean) feeds
their chosen names into induction. The
[open example](../../Examples/SmoothOpenCode.lean) retains these
applications alongside code-refl. For a term-valued use,
`dependent_term` takes a section of the inner match as branch.
It produces a section of Code on pairs whose restriction along
the first box is the image of that branch under the outer unit.

## Flat of Path and the two matches of Family

A flat type applied to a path has two potential names. One can classify
the resulting display afresh or apply the generic Flat operation to
the Path name. Open Code uses the latter.
[`Types.flatten`](../../SquareKit/Internal/Cubical/SmoothCompositionalFlat.lean)
pulls back the generic name along the Flat square of the classifying
map. It carries the transported local operations. `flatten_pre` compares
both the name and the total map after changing context. There is no
claim that another choice of filling would give the same name.

In [the open example](../../Examples/SmoothOpenCode.lean), `actual`
uses the original square of the generic display. `Types.own_identity`
identifies its classifying map. `branch_type` reads the two boxes
as the generic Flat type on the marked Path name. `branch_term` reads
a boxed path through both units as the generic box on the classified
term, including after changing its base. `branch_refl` gives this same
description for the term used by `term_at_diagonal`.

For Family, an extension along the composite leaf alone would only
supply the final computation. Factor the pulled leaf through the
pullback of the outer leaf.
[`TwoSteps`](../../SquareKit/Internal/Cubical/SmoothTwoSteps.lean)
retains the two applications of universe-valued elimination. The
outer branch is the exact result of the inner application. Thus
`outer` computes with a free ordinary Flat path. `inner` computes
on its box. Pasting gives `both`.

[`Marked.staged`](../../SquareKit/Internal/Cubical/SmoothStagedFamily.lean)
uses the path leaf and the unit of the inner Code extension.
[`staged_binding`](../../SquareKit/Internal/Cubical/SmoothStagedBinding.lean)
supplies their result to `binding_with` at the motive parameter,
before the datum is chosen. The witness in `diagonal_decode` ties
both applications to the family name used in transport. This gives
semantic computations at the chosen presentation. Substitution of
source expressions for the motive and datum is still open.

## Both Family matches after substitution

[A change of parameters](../../SquareKit/Internal/Cubical/SmoothTwoStepsChange.lean)
acts on the parameter, total space and input. The induced map on
the intermediate pullback preserves the inner leaf and composes
by uniqueness. Apply naturality to the first run. Its result
comparison gives the branch equation required by the second run.
Thus a new pair of applications of the same rules computes the
restricted family, including its value at the intermediate leaf.

[Add the datum](../../SquareKit/Internal/Cubical/SmoothStagedChange.lean)
using the two pullbacks already present in the binding. Then
[supply an instance](../../SquareKit/Internal/Cubical/SmoothStagedInstance.lean)
using its first point and triple maps. The triple square determines
the input square by pullback cancellation. The intermediate result
agrees under the two changes and their composite. On the composite
leaf the family reads the classified motive.

At a section of the changed triple projection the centered path
and its cancellation square pull back along the same maps. The
transport witness retains both the generic and the specialized
value and computation line in decoder coordinates.
[The client](../../Examples/SmoothStagedChange.lean) changes the type,
classifies the supplied local family, and obtains the runs and
transport reading at one instance. This does not identify fresh
transport choices. Deriving all these maps from typed source
replacements remains open.

## Typed substitutions at the staged Family

[Extract the two rules and their run](../../SquareKit/Internal/Cubical/SmoothStagedReading.lean)
from the induction construction before supplying either input.
The binding agrees with the induction rule. At each instance
`Stages.Reads` retains the intermediate result compared with the
original run, the second match and the transport reading at the
same parameter, first point, triple, value and computation line.

[Compare the fresh applications](../../SquareKit/Internal/Cubical/SmoothStagedSubstitution.lean)
at a fixed stage choice. The sole constructor of `Together` uses
one instance and its reading on both sides. For the box path,
substitution identifies the interpreted endpoint and loop. For
recovery, first identify the two endpoints of the path display.
The common datum line then determines its representative in that
display. Uniqueness at the fixed rule and classification gives
the same instance, including the entire computation.

[The examples](../../Examples/SmoothStagedReading.lean) use the
second endpoint followed by reflexivity, then the endpoint
expressions and the pieces of the recovery datum. The mapped
computation of the first application enters the chosen composition
square. The second application computes at its path. Both allow
the same stage choice at the named decoder. Comparing these
readings through further type changes and arbitrary dependent
binders remains open.

## Extending both zones by a dependent variable

[The two zones](../../SquareKit/Internal/Cubical/SmoothZones.lean)
are a cubical context K and an ordinary display over δK. A change
consists of maps on K and on the ordinary context making the square
commute. Neither map has to be invertible or cartesian.

For a display p over U, take a name in U. An ordinary declaration
uses a name on the whole context. Its extension keeps K and pulls
p back along the name. A crisp declaration requires a name on δK.
Pull back p at the point, change the ordinary context along the
resulting projection and take the counit on the chosen point.
The new variable and the projection determine a substitution
uniquely in each case. Pairing commutes with
[precomposition](../../SquareKit/Internal/Cubical/SmoothZoneChange.lean).
[Lifting](../../SquareKit/Internal/Cubical/SmoothZoneLifts.lean)
gives cartesian squares for ordinary declarations and for both
coordinates of a crisp declaration.

[The client](../../Examples/SmoothTypedZones.lean) recovers the
existing crisp argument map. It extends the ordinary context by
a variable of Code at two typed ordinary endpoints. The decoder
square recovers a map into the chosen Code display. Both coordinates
commute with changes of the valuation. On the diagonal, plugging
code-refl into the extension recovers its whole map into this display.
This supplies the generic valuation used below.

## Simultaneous substitution for Code variables

Take the typed prefix Γ from the two-zone syntax. Each further
ordinary declaration c has type Code u v where u and v have type
Flat A in Γ. This adds a layer of declarations indexed by a type I.
The endpoints can depend on Γ. No endpoint in this layer mentions
a variable from the same layer.

A [boundary](../../SquareKit/Internal/Cubical/SmoothCodeBoundary.lean)
packages A, u, v and their typings. Two boundaries at the same source
type agree by conversion at **each** endpoint.
[`CodeTerm`](../../SquareKit/Internal/Cubical/SmoothCodeTerm.lean)
admits a variable from I or code-refl at an ordinary term of type
Flat A. These are ordinary terms. They do not enter the grammar of
crisp box arguments. An assignment over a typed prefix substitution
checks each term against the substituted boundary. Its definition
requires no semantic input. Assignment composition uses substitution
of the two conversions and the syntactic pasting law for boundaries.

[Evaluation](../../SquareKit/Internal/Cubical/SmoothCodeValuation.lean)
uses one PathCode and its chosen reflexivity. A valuation supplies a
map to the outer Code display for each variable. `Valid` places the
map over its two evaluated arguments. `eval_over` proves this for
every term. `Assignment.valid` pulls the valuation back along a typed
assignment, using `congr_args` to handle conversion. `eval_subst`
compares the full maps. Evaluation also commutes with arbitrary
changes of both zones. Identity and composition hold for the action
on maps, including the change of the prefix valuation in composition.

[The example](../../Examples/SmoothOpenVariable.lean) starts with
u, v and c of type Code u v. The first substitution changes A to
Flat B and u to box x, keeping v and the variable of the changed Code.
`generic` interprets this variable by the generic term of the
extension above. Only the next substitution, changing B to Flat C,
places the endpoints on the same diagonal. Now `close` supplies
code-refl. `whole` compares the successive and composite terms and
checks their display and decoder coordinates. `converted` substitutes
a different representative using the counit computation and obtains
the same map.

## Code bodies under a binder

[Weakening](../../SquareKit/Internal/Cubical/SmoothCodeScope.lean)
acts on both endpoints of every declaration. An assignment lifted
under a fresh variable in either zone weakens the assigned terms
and preserves both endpoint conversions. `boundary_plug` compares
the types obtained by lifting and instantiating in either order.
For a body over the weakened Code declarations, `lift_plug` gives
the corresponding syntactic equality of terms.

[Application](../../SquareKit/Internal/Cubical/SmoothCodeApplication.lean)
takes a crisp binder with a Code body. Evaluate the prefix at the
generic variable. Restrict the free Code variables along the ordinary
projection. `run_over` places the evaluated body over the resulting
endpoint pair, which can mention the new variable. Curry the resulting
section of the pulled Code display. Applying this section to a typed
crisp argument and projecting to the display gives exactly evaluation
after plugging. `application_pre` and `application_subst` compare those
maps after changes of valuation and simultaneous source assignments.

[The tests](../../Examples/SmoothUnderCode.lean) use the middle
context with its free ordinary Code variable. One body returns
that variable. A second uses code-refl at the box of the fresh
crisp argument. Before the closing substitution these bodies need
not even have the same type. Applying them at the pivot after that
substitution gives the same diagonal code-refl map. This interprets
application of a contextual body. First-class functions and bodies
using more operations on the captured variable remain outside this
syntax.

## Ordinary matches at Code motives

[`CodeElim.Elim`](../../SquareKit/Internal/Cubical/SmoothMatchSyntax.lean)
uses a boundary over a fresh ordinary variable `z : Flat A`. Its
branch is a Code term over a fresh crisp `x : A`. The branch boundary
must convert to the motive at the weakened box of `x`. A simultaneous
assignment lifts under each binder. The two ways of substituting into
the branch type agree by `branch_type`.

[`calculate`](../../SquareKit/Internal/Cubical/SmoothMatchComputation.lean)
applies a single local rule to the interpreted motive and branch. For
an ordinary argument, `termAt` pairs the resulting decoded term with
the endpoints of the instantiated motive. At a box, `term_box` gives
the branch with the crisp argument plugged in, as a map into the
outer Code display.

[`term_change`](../../SquareKit/Internal/Cubical/SmoothMatchNatural.lean)
allows a simultaneous assignment and a commuting change of valuations.
It compares the two pullbacks, the branch on the raw extension, the
motive on the reflected extension and the argument section. Naturality
of the rule then gives equality of the resulting terms after restriction.
Both runs use the same rule and code-refl. With identity context maps
and the induced valuation this gives `term_subst`.

[Checked examples](../../Examples/SmoothCodeElim.lean) use the varying
motive `Code z z` and a constant motive with a free ordinary branch
`c : Code u v`. In `close_branch`, the assignment changes the type,
brings the endpoints to the diagonal and sends `c` to code-refl.
Substitution and computation recover that whole map.

## Dependent variables in the branch

[`Body`](../../SquareKit/Internal/Cubical/SmoothMatchSyntax.lean)
checks Code declarations in the context extended by the fresh crisp
point. The ordinary endpoint of the motive remains out of scope there.
`Elim` specializes this rule to weakened declarations. A replacement
assigns a term in the new branch to each declaration, checking its
boundary up to conversion under the lifted substitution.

[The two raw extensions](../../SquareKit/Internal/Cubical/SmoothMatchBody.lean)
for a substitution over an unchanged base are canonically isomorphic.
Both projections determine each inverse equation.
[The induced valuation](../../SquareKit/Internal/Cubical/SmoothMatchAssignment.lean)
evaluates each assigned term and precomposes with the inverse.
`Body.act_valid` checks both endpoints and `Body.term_subst` compares
the entire output at a fixed rule. At a box, `Body.compute` evaluates
the substituted branch with each declaration restricted along the
argument section.

[The mixed example](../../Examples/SmoothMatchBody.lean) matches into
`Code z v` with a variable of type `Code (box x) v` over fresh `x`.
After the first substitution the result at the box has the boundary
of the earlier free variable with ordinary second endpoint. A second
change reads the original match at the twice-boxed point. The variable
is still an input over the whole fresh-point context. A separate test
replaces a variable over the varying diagonal by code-refl at the
fresh point and computes the resulting match.

## One induction for the open decoder

[`Named.Induces`](../../SquareKit/Internal/Cubical/SmoothNamedTrace.lean)
identifies the induction used in the comparison with the rule of a
specific binding. The exchange is the instance at the supplied
classifier. Both matches producing the family before the datum are
retained at this binding. [`Named.Comparison`](../../SquareKit/Internal/Cubical/SmoothNamedRecovery.lean)
keeps the application to box-path, both induction witnesses for the
based decoder, the actual extension to ordinary endpoints and its
inverse by transport. The extension restricts in both directions
and on both homotopies. Its computation at code-refl restricts to
the original box-path computation line.

[`PathCode.realize`](../../SquareKit/Internal/Cubical/SmoothOpenDecode.lean)
constructs this data at the generic marked family. Its code-refl and
decoder are available together. [`actual`](../../Examples/SmoothOpenDecode.lean)
uses the original classifier `Types.own`. With a valid valuation of
free Code variables, `decoded_over` gives the interpreted pair of
endpoints. For arbitrary variable maps, `decoded_subst` preserves the
decoded map and the recovery line under substitution at this decoder.
The examples keep the second endpoint free and then send the variable
to code-refl. They also test arbitrary maps to the raw path object
and the based path object, recovering the two induction lines after
restriction. These last tests take semantic path arguments.

## Crisp path arguments

A [path declaration](../../SquareKit/Internal/Cubical/SmoothPathBoundary.lean)
has two crisp endpoints of a common type. [Terms](../../SquareKit/Internal/Cubical/SmoothPathTerm.lean)
are variables or reflexivity at a crisp argument. Assignments check
conversion on both substituted endpoints. Boxing sends this syntax
to ordinary Code variables and code-refl at the weakened box. This
translation commutes with simultaneous substitution.

[Evaluation](../../SquareKit/Internal/Cubical/SmoothPathValuation.lean)
gives a map of point contexts into the points of the generic path
object. Validity checks its two projections before weakening along
the ordinary context map. [Boxing](../../SquareKit/Internal/Cubical/SmoothPathBox.lean)
then uses the two units of the chosen Code matches. On reflexivity
the resulting term agrees with the code-refl of the named decoder.
For a valid path valuation the boxed valuation has the specified Code
boundaries. For every argument the decoded box is the chosen box-path
branch followed by the comparison to ordinary endpoints. The line
recovering the box is the restriction of the crisp induction line.
[Substitution](../../SquareKit/Internal/Cubical/SmoothPathSubstitution.lean)
preserves both maps and the recovery line.

[Checked uses](../../Examples/SmoothPathTerm.lean) take the generic
path at the identity map and restrict along an arbitrary map of point
contexts. A separate test changes the type twice, substituting
reflexivity for the path in the second step. Using the counit of a box
in the diagonal argument gives the same path valuation.

## Comparing induction applications

Fix the induction rule and cartesian presentations of the first
argument and path. For two applications, equality of the classified
motives determines the [motive parameter](../../SquareKit/Internal/Cubical/SmoothMotiveParameter.lean)
by evaluation on the whole path context. The resulting first context
is the same by pullback uniqueness. Equality of the classified data
then determines the [remaining parameter and both context maps](../../SquareKit/Internal/Cubical/SmoothInstanceUnique.lean).
The applications may have different target displays. A comparison
over the classifier respecting the original motive and datum gives
[equality of the values and computation lines](../../SquareKit/Internal/Cubical/SmoothInstanceChange.lean)
after applying the comparison. For lines, use both coordinates of
the trace map in the classifying pullback.

[`specialize_target`](../../SquareKit/Internal/Cubical/SmoothInstanceTarget.lean)
runs the rule after changing the two argument contexts and pulling
back the target. The diagonal must be preserved. The target name and
total map come from the original classifying square. This proves no
uniqueness of independently chosen classifiers. At a type name,
`at_name` constructs both argument pullbacks, the new diagonal and
the lifted datum in the fiber of the restricted motive. It compares
the new application with restriction, and also compares any application
over the unchanged target with those restricted inputs.

[Both tests](../../Examples/SmoothInstanceChange.lean) use the named
decoder's box-path application and its path-valued induction with the
composite datum for encode-box-path. The second test specializes the
name to two iterations of Flat. It uses a single change at this name.

## Changing the type and first endpoint

[The argument graphs](../../SquareKit/Internal/Cubical/SmoothInstanceGraph.lean)
are sections of the two context pullbacks at a new type name.
The path section agrees with the changed diagonal at reflexivity by
the two projections. Reading the application in the pulled target
at these sections recovers the parameter maps, motive, datum, value
and computation line of the original application at the arguments.
Only the changes of context used to construct the pullbacks must be
cartesian.

[Typed arguments](../../SquareKit/Internal/Cubical/SmoothPathArguments.lean)
record the evaluated name, both endpoints and the path. Validity
determines the first three from the path map. Evaluation after
substitution agrees with evaluation in the induced valuation, and
successive assignments agree with their composite.
[Both induction applications](../../SquareKit/Internal/Cubical/SmoothPathInstance.lean)
of the named decoder admit the graph comparison at these arguments.

[The test](../../Examples/SmoothPathInstance.lean) sends A to Flat B
and x to box b, then B to Flat C and b to box c. The second endpoint
and path are still variables. Pulling back the first projection of
the generic path object along the twice-boxed point supplies such a
valuation. Successive and pasted assignments give the same box-path,
recovery line and both computation lines of the fixed decoder. A
further substitution sends the path to reflexivity. The computations
end at the chosen reflexivity datum and the composite datum of
encode-box-path. This test uses the semantic induction applications directly.

## Open expressions for the recovery datum

[The diagonal grammar](../../SquareKit/Internal/Cubical/SmoothDatumSyntax.lean)
uses three nodes in Code at the box of a crisp point. They are encode
of box-path at reflexivity, encode of reflexivity, and boxed reflexivity.
Each variable has specified source and target nodes. The primitives
are the mapped box-path computation and encode-refl. Reflexivity,
reversal and composition generate paths, with a shared middle node
for composition. An assignment replaces variables with expressions
at the same endpoints.

[Evaluation](../../SquareKit/Internal/Cubical/SmoothDatumEvaluation.lean)
retains each composition square. A valid valuation gives both endpoints
and verticality for every reading. Lawful composition gives existence.
[Substitution](../../SquareKit/Internal/Cubical/SmoothDatumChange.lean)
with specified readings for the assigned expressions preserves the
result line and uses the original squares at composition nodes.
Restriction pulls back [the square](../../SquareKit/Internal/Cubical/SmoothCompositeChange.lean)
along the cylinder map. It commutes with substitution and composes
on the full reading. There is no uniqueness assertion for fillings.

[At the named decoder](../../SquareKit/Internal/Cubical/SmoothRecoveryDatum.lean)
the first primitive uses the actual beta line followed by the inverse
map. The second uses reversed transport at reflexivity. The chosen
square is the one used to construct the recovery. The [client](../../Examples/SmoothRecoveryDatum.lean)
substitutes both primitives into an open composite. It recovers the
same reading and checks the restricted square, datum and computation
endpoint after two type and first-point changes. A further test uses
the general existence theorem on a composite followed by its reverse.

## Path-valued motives over the generic triple

[The scope](../../SquareKit/Internal/Cubical/SmoothMotiveSyntax.lean)
has two sorts of variables. An endpoint variable ranges over terms of
Code at the two boxed endpoints, in the context of crisp x, y and
p from x to y. Its index specifies the node at reflexivity. A datum
variable ranges over lines between such nodes at x. A motive is a
path between two endpoint expressions. Its datum must have the two
indicated indices. Substitution replaces both sorts by open expressions
and satisfies identity and composition.

[Valuations](../../SquareKit/Internal/Cubical/SmoothMotiveValues.lean)
give maps over the generic triple with their diagonal equations and
valid lines at the first point. For any substitution into a valuation,
`act` obtains an induced valuation with readings of the assigned lines.
[Induction](../../SquareKit/Internal/Cubical/SmoothMotiveInduction.lean)
uses the chosen rule on the path display of the two interpreted terms.
The diagonal equations give the boundary needed to run this rule on
any reading of the datum. The output is a vertical path with the two
specified endpoints. Its computation is a square read from the whole
beta line, with the value at reflexivity and the datum as opposite sides.

[Uniqueness](../../SquareKit/Internal/Cubical/SmoothPathResultUnique.lean)
uses the same rule, classification, path family and datum line.
The projection and the line determine the map representing the datum.
The earlier parameter comparison then determines the entire application.
[Simultaneous substitution](../../SquareKit/Internal/Cubical/SmoothMotiveSubstitution.lean)
compares fresh applications at the transported reading, including the
three parameter maps, result path and computation square. The comparison
does not identify different readings of a composite.

[The test](../../Examples/SmoothMotiveInduction.lean) substitutes
encode of box-path and box of p for the endpoint variables and an open
composite for the datum. A second assignment supplies both components.
With the square from the named decoder, the fresh application agrees with
its encode-box-path recovery. The changed-argument test compares the
result and square after two substitutions with the same observations
at the pasted substitution.

## Deriving box-path before encoding

[The first input](../../SquareKit/Internal/Cubical/SmoothBoxInput.lean)
has two contextual bodies. The motive is the path from box x to an
endpoint over x,y,p that restricts to box x on the diagonal. The
datum is a loop there over x. Each body may be a variable. The
endpoint also admits box x and box y, and the loop admits reflexivity.
[The two endpoint maps](../../SquareKit/Internal/Cubical/SmoothBoxInputValues.lean)
have the required projection and diagonal. A loop variable needs only
its projection to box x in the singleton path display.

[The rule application](../../SquareKit/Internal/Cubical/SmoothBoxInputRun.lean)
requires the marked family and the crisp rule. It reads the path and
the square with its two computation sides before choosing a decoder.
[Changing both bodies](../../SquareKit/Internal/Cubical/SmoothBoxInputChange.lean)
preserves the three parameter maps, entire value and beta line, and
hence the path and square.

[For the second endpoint and reflexivity](../../SquareKit/Internal/Cubical/SmoothBoxInputEncode.lean)
the inner Code square identifies the motive map, and the projection
and constant line determine the reflexivity point. A fresh application
therefore agrees with the specified decoder branch at the same rule.
The transport endpoint applied to its value and beta gives the encoded
endpoint of the next motive and its mapped computation. Reversing
transport at the source reflexivity point supplies the other component.
The original composition square has exactly these sides.

[The client](../../Examples/SmoothBoxInput.lean) first supplies box y
and then reflexivity. It compares both applications through the
composite datum and restricts the first application and its mapped
beta at typed arguments. The connection uses equalities of interpreted
maps. The path-valued grammar above still uses names for encode of
box-path and the two datum primitives. A general term former for
transport or congruence is outside these two input grammars.

## Ordinary affine KL through the section adjunction

The [ordinary client](../../SquareKit/SmoothOpenKL.lean) on the open
site uses sheaves of sets and the first-order disk. Its argument is
the first factor of the sheaf product. On embedding as cube-constant
presheaves, the [section adjunction](../../SquareKit/Internal/Cubical/SmoothSectionSpace.lean)
puts the parameter first in the pullback. The flipped product square
identifies the two presentations.

[Transpose](../../SquareKit/Internal/Cubical/SmoothConstantTranspose.lean)
the embedded body by the inverse of `SectionSpace.read`. Evaluating
the transported sheaf curry on a generalized pair recovers the same
body by both projections. Injectivity of `read` identifies these maps
in the slice. Postcomposition with the exponential comparison gives
the embedded sheaf curry. This commutes with changing the parameter.

[The affine test](../../Examples/SmoothAffineTranspose.lean) identifies
the transpose of evaluation and the transpose of the affine body.
Both inverse equations hold with the open-site KL inverse transported
by the comparison. Any pair of coefficient maps is recovered after
parameter substitution. An uncurried sheaf function gives the same
coefficients as the direct inverse. Transposing the increment recovers
the direct derivative. These results use the ordinary sheaf universe
at Type 0 and require no modal inputs. They do not supply the internal
truncation comparisons for #748.

## Coherence after both named matches

[Restrict the named decoder](../../SquareKit/Internal/Cubical/SmoothNamedCoherence.lean)
at the first box and then the second. Pasting the two path squares
identifies the target over the pair of boxes. The two maps and both
inverse lines commute with the composite restrictions. The computation
at reflexivity projects to the actual box-path computation, including
when that term is obtained from the open induction input.

[The coherence client](../../Examples/SmoothNamedCoherence.lean)
uses the restricted computation as input to the same path-valued rule.
For counit, postcompose with the action of counit on paths. For
naturality, lift a map of total families over a map of type parameters
through both endpoint contexts. Compose the mapped computation with
the reverse of the target computation at the changed first argument.
Both lines restrict on the box to the corresponding induction terms.
This covers maps on the supplied total families.

## Functions between two fibers

For two type names over the same crisp parameter, take their actual
pullbacks of the universal display. The function may be any map
between these displays over the parameter. No extension to the
universal family is needed.

[Pull the comparison](../../SquareKit/Internal/Cubical/SmoothComparisonPull.lean)
through the changed endpoint square. The constant line at the first
box gives the new reflexivity witness. The original computation lifts
between the resulting endpoints by the path pullback. Both inverse
homotopies lift through their respective squares.

[Specialize the rule](../../SquareKit/Internal/Cubical/SmoothFiberComparison.lean)
with the first point and based path pullbacks determined by the type
name. This supplies based induction at the new diagonal. Apply this
specialized rule to the composite formed from the two lifted
computations. [The test](../../Examples/SmoothFiberComparison.lean)
uses a single named decoder for both types, traces the two recovery
lines and computation back through both boxes, and reads the
naturality line and its computation at the supplied function.

## Changing the parameter of a function

[Specialize afresh](../../SquareKit/Internal/Cubical/SmoothFiberRestriction.lean)
at the composite type name using the pasted display square. The two
endpoint maps into the named family agree by pullback uniqueness.
Cancel the outer squares using uniqueness of the restricted inverse
data. This compares both maps and both recovery lines. For computation,
the map into the original path family and the projection to the changed
first point jointly determine the whole line.

[Change the function](../../SquareKit/Internal/Cubical/SmoothFiberNatural.lean)
by a commuting square over the parameter change. The square lifts
through both endpoint contexts. [The example](../../Examples/SmoothFiberRestriction.lean)
pulls the line returned by the original naturality application through
the target square and recovers both changed composites as endpoints.

The [composition square](../../SquareKit/Internal/Cubical/SmoothCompositePull.lean)
lifts with the two specified sides. Pull the line over the cylinder
through the target square. Its restriction at the top is constant
by the two pullback projections. The opposite edge gives the changed
composite. [For naturality](../../SquareKit/Internal/Cubical/SmoothFiberSquare.lean),
the source side commutes by the square of maps on boxed paths.
The other side uses the function square on the first argument
and reverses the changed target computation.

[The datum check](../../Examples/SmoothFiberSquare.lean) uses the
same endpoint maps for this square and the naturality line. The
changed composite projects to the datum read at the final endpoint
of the original induction computation.

## Reapplying the naturality branch

[Reapply a path-valued rule](../../SquareKit/Internal/Cubical/SmoothPathReapply.lean)
in a changed family of paths. Use the display square to transport the
original classification. Lift the datum along the map of path families.
The two pullback projections identify its reading with the given
changed line. The same argument identifies the reading of the new
value. The parameter, first point, path argument and whole computation
are compared by specialization of the original rule.

[For naturality](../../SquareKit/Internal/Cubical/SmoothFiberBranch.lean)
the based path square comes from the source endpoint change.
The changed datum is the composite from the lifted composition square.
The changed value reads as the restriction of the changed naturality
line at the box. The [same test](../../Examples/SmoothFiberSquare.lean)
reads the entire induction computation over the cylinder. This uses
the chosen ordinary extension pulled back along the function square.
No uniqueness of ordinary extensions or equality between independent
classifications is assumed.

## Specializing the counit

The [named counit](../../SquareKit/Internal/Cubical/SmoothFiberCounit.lean)
compares the action of evaluation on the decoded path with evaluation
of the boxed path. Pull the point evaluation and the path evaluation
along their respective display squares. Both retain strict computation
at the box. The action on paths takes the changed decoder computation
to the changed datum for the path-valued rule.

[Reapplication at an ordinary extension](../../SquareKit/Internal/Cubical/SmoothPathReapply.lean)
now serves both naturality and counit. Restriction at the branch
commutes with the change of parameters by the square of branch
inclusions. The two endpoints give the required comparison of path
families. [The counit test](../../Examples/SmoothFiberCounit.lean)
uses a free input and reads the changed computation over the cylinder.
The two evaluations come from the named family throughout.

## Action on equivalences at two names

[Use the named comparison](../../SquareKit/Internal/Cubical/SmoothFiberAction.lean)
at both fibers over one parameter. For each inverse law, lift the
supplied homotopy to the first endpoint and form its path argument
at the second. Apply the specialized decoder to its box. Projection
through the two endpoint contexts recovers the mapped endpoints.
[Extension over the leaf](../../SquareKit/Internal/Cubical/SmoothFixedHomotopy.lean)
and [assembly of the inverse](../../SquareKit/Internal/Cubical/SmoothFixedAction.lean)
retain this choice of line.

[The tests](../../Examples/SmoothFiberAction.lean) project both
recoveries at boxes to the original named decoder. The same path
arguments read back as the given inverse homotopies on raw inputs.
For a free internal equivalence section, read its represented function
and inverse data, then represent the actual Flat map of that function
by an internal equivalence. The constructed vertical inverse has the
mapped inverse as its backward map. No equality of independently
read inverse structures is required.

## The generic equivalence parameter

Over two named types, take the crisp context of the internal
equivalence display. Its ordinary value is evaluation. Pull both
types to this context, read the represented map and inverse data
and [apply the named comparison](../../SquareKit/Internal/Cubical/SmoothEquivInput.lean)
there. The resulting internal term lives in the equivalence display
of the Flat images of the pulled types.

[Restrict both inverses](../../SquareKit/Internal/Cubical/SmoothMappedRestriction.lean)
at a supplied crisp argument. The forward and backward maps of the
second restriction are the Flat images of those of the first, by
the display squares. For an argument on given cartesian presentations,
factor them through the two generic pullbacks. Evaluation of the
represented map identifies the restricted function with the supplied
one. [The section test](../../Examples/SmoothEquivInput.lean) supplies
an equivalence and changes the ambient parameter. Both mapped recovery
lines are the restrictions of the selected generic lines. This retains
the generic choices without comparing independently read inverse data.

To [abstract over the crisp equivalence](../../SquareKit/Internal/Cubical/SmoothEquivAbstraction.lean),
use the Flat display squares to package the same mapped inverse
in the equivalence display over the original context. Classify the
resulting map from the crisp parameter into that display. Evaluation
on the function graph at a supplied argument recovers the chosen
representative by precomposition. This gives strict substitution for
the resulting term. [The application test](../../Examples/SmoothEquivAbstraction.lean)
changes the context of a section and checks its represented map on
the supplied pullbacks, together with both restricted recovery lines.
The local and ambient packages share the mapped inverse data. Their
internal proof components have not been identified.

## Projecting evidence at flat-map

The source `flat-preserves-isEquiv` in `CrispIdentity.agda` pairs
a crisp function with its evidence, applies `flat-equivalence` and
takes the second projection. To interpret that projection, fix the
two cartesian squares and a map between their domains over the
parameter. [Transpose the map](../../SquareKit/Internal/Cubical/SmoothEquivProjection.lean)
into the original function display. A proof at this map is a lift of
the transpose through the isEquiv display. The arrow into the total
space is the pair. Reading it gives the specified function by
evaluation and the range pullback. Conversely, the domain pullback
and extensionality identify the first projection of any representative
with this transpose.

[Apply the existing abstraction](../../SquareKit/Internal/Cubical/SmoothFlatEquivProof.lean)
to this pair. Its first projection is the transpose of flat-map on the
supplied function. The proof at flat-map keeps this very application
as its total term. Under a further crisp substitution both the function
name and the evidence restrict by composition. The [client](../../Examples/SmoothFlatEquivProof.lean)
checks both projections and exhibits the mapped inverse and both
restricted recovery lines alongside them. This uses the chosen generic
inverse throughout. Equality of functions alone gives no identification
of separately chosen evidence here.

## The generic function parameter

For naturality the argument can be any crisp function. Pull both
types back along the parameter of the function display at the point.
[Evaluate the generic function](../../SquareKit/Internal/Cubical/SmoothFunctionInput.lean)
on the first pullback and lift through the second. For a supplied
argument, factor its two type presentations through the generic ones.
Naturality of evaluation and the point counit equation give the
commuting square with the supplied map.

[Choose the composite and induction once](../../SquareKit/Internal/Cubical/SmoothFunctionNaturality.lean)
at that generic function. The square lets us apply the same
restriction argument as in the datum check above. In particular,
the induction parameter, its computation square and the ordinary
naturality line all restrict from this one choice.
[The function test](../../Examples/SmoothFunctionInput.lean) starts
with any map between the pulled types, constructs its argument by
transposition and reads back the restricted line and parameter.

## Congruence at moving endpoints

[Lift a function](../../SquareKit/Internal/Cubical/SmoothCongMap.lean)
over the common base through the two marked displays. The first
target pullback determines the map on pairs from its projections.
The second determines the map on the last display. Thus the
maps chosen for a naturality proof agree with these lifts. A
function from a type to itself can move both endpoints.

[The three actions](../../SquareKit/Internal/Cubical/SmoothCongAction.lean)
on paths, Flat of paths and paths of Flat preserve identity and
composition. Projecting the evaluated lines along both displays
recovers postcomposition by the function and by its Flat action
respectively. [The function specialization](../../SquareKit/Internal/Cubical/SmoothFunctionNaturality.lean)
now retains the first projection equation from
[the lifted square](../../SquareKit/Internal/Cubical/SmoothFiberNatural.lean).
It therefore supplies the same maps on both sides of naturality.

[The client](../../Examples/SmoothCongMap.lean) reads the specialized
line at an arbitrary argument and compares it to the generic line.
Composition here concerns the actions. No equality of independently
chosen naturality proofs follows.

## Substituting functions and path arguments

[Declare each path variable](../../SquareKit/Internal/Cubical/SmoothCongSyntax.lean)
with two crisp endpoint expressions at a vertex of the function
diagram. Crisp paths admit variables, reflexivity and congruence.
Ordinary arguments admit variables in Flat of a path type, weakened
boxes and Flat maps of congruences. A substitution replaces the
function words, endpoint terms and path arguments. The replacement
must have both substituted endpoints literally. This covers the
displayed substitutions without a general conversion procedure.

[Choose the fibers](../../SquareKit/Internal/Cubical/SmoothCongValues.lean)
at the given names and classifying squares of one decoder. At the
point context, the two endpoint evaluations determine a unique
pair. [Evaluation](../../SquareKit/Internal/Cubical/SmoothCongEvaluation.lean)
projects to that pair in the crisp context. For a free ordinary
argument the projection must factor through the ordinary context
map and the same crisp pair. This excludes an ordinary parameter
that varies the endpoints independently of the crisp context.
[Substitution](../../SquareKit/Internal/Cubical/SmoothCongSubstitution.lean)
preserves this condition and the evaluated argument, using the
original fibers at the substituted vertices.

[The graph test](../../Examples/SmoothCongTerm.lean) sends f to
h followed by f and maps the argument by h. Both endpoint
expressions see h twice before f, even when h moves the points.
A second substitution supplies a box. Reflexivity can then replace
the crisp path after identifying its endpoints. The negative test
rejects that box of reflexivity with the two distinct variable
names unchanged.

## Naturality through typed path assignments

[Apply comparison naturality](../../SquareKit/Internal/Cubical/SmoothCongNatural.lean)
at a word of crisp functions and a free ordinary Flat argument.
The existing induction at the interpreted map gives a line from
mapping the decoded path to decoding the mapped argument. Its
projection is constant at the mapped crisp pair. On a weakened box
it restricts to the specified induction branch.

[At boxed reflexivity](../../SquareKit/Internal/Cubical/SmoothCongComputation.lean)
the computation square starts at that line and finishes at the
path of the composition square. The sides of the latter recover
the mapped reflexivity computation and the target computation.
The second computation enters the composite reversed, so its
trace runs forward along the right edge of the square.

[The tests](../../Examples/SmoothCongNatural.lean) replace the
function and argument together, supply a box, paste assignments,
and identify endpoints. Both squares respect substitution of
the point and function, and restrict with the line under context
change. The two sides use a single induction at the substituted
word.

## Supplying a word to the generic function

[Name the supplied map](../../SquareKit/Internal/Cubical/SmoothFunctionSpecialization.lean)
over the identity change of the base. Evaluation at the name is
the original map. The two projections back from the generic
function context recover the original total maps, and the name
equation recovers the base names. This allows the supplied
fibers to serve at the composite presentations with their
displays, comparisons, recoveries and reflexivity lines unchanged.
Reapply the generic induction at those presentations.

[First choose the generic induction](../../SquareKit/Internal/Cubical/SmoothCongGraph.lean)
at a pair of vertices. Every word between them then supplies an
application. The line has the required endpoint maps and lies
over the mapped pair. It projects to the original generic line.
Reindex this same application when replacing a word and argument.
This does not identify the line with an independently chosen
induction at that word.

[The client](../../Examples/SmoothCongGraph.lean) evaluates a
substituted word at a mapped ordinary argument, then checks the
generic branch at a weakened box. The branch parameter and both
context maps come from the original application by composition.
The chosen composition square projects to the generic square
along the cylinder of the first point map.

## Counit on typed path arguments

For `comparison-counit` in `CrispFlatPathCoherence.agda`, specialize
one named counit at a vertex of the diagram. The two evaluations
are the pulled counits for the point display and its path display.
[Apply the line](../../SquareKit/Internal/Cubical/SmoothCongCounit.lean)
at an ordinary argument over its declared crisp pair. The first
endpoint maps the decoded path by point evaluation. The second
evaluates the input by path evaluation. Projection gives the named
line at the mapped input.

A weakened box reads the reapplication of the induction branch.
At boxed reflexivity its computation square ends at the reflexivity
line of the comparison mapped by point evaluation. The whole square
reindexes along with the line.

[Represent the same decoder](../../SquareKit/Internal/Cubical/SmoothCongRecovery.lean)
using the recovery from ordinary cubical path induction restricted
through the two boxes to the chosen fiber. The center of the
internal equivalence reads back as its encoder paired with this
right recovery. The left recovery is unchanged. The [client](../../Examples/SmoothCongCounit.lean)
checks its endpoints alongside counit at a free argument, moves
the pair by an endomorphism and checks the box and diagonal cases.
The substitution equations keep the chosen application throughout.

## Applying Flat to a crisp homotopy

For `flat-homotopy` in `CrispIdentity.agda`, interpret the supplied
crisp homotopy between parallel function words as a vertical line
over the crisp base. The [lift](../../SquareKit/Internal/Cubical/SmoothCongHomotopy.lean)
uses the comparison at the target. Its source may be a different
type. Retain the argument of the decoder chosen in the lift.

[At an ordinary input](../../SquareKit/Internal/Cubical/SmoothHomotopyApplication.lean)
the line joins the applications of the two mapped functions.
At a weakened box of a crisp term x the line computes by decoding
the boxed argument. Both projections of that argument give the
interpreted endpoint pair at x by pullback uniqueness. Evaluating
the underlying path recovers the entire supplied homotopy at x.

[The client](../../Examples/SmoothCongHomotopy.lean) compares f
and h ≫ f, moves x by h and substitutes into both words and the
input. The same lift supplies the line and argument under replacement
and change of context. This takes the homotopy as a premise and
does not compare independently chosen lifts.

## Code-valued functions

[The source function layer](../../SquareKit/Internal/Cubical/SmoothCodeFunction.lean)
admits a variable or an abstraction over one crisp argument. The
codomain is a Code boundary in the extension. A contextual variable
in the body stands for its function at the fresh argument. Application
takes a typed crisp term and produces a Code term in the context of
the declarations instantiated at that term. The interpretation reads
the supplied dependent sections by uncurrying and curries the body.
At a variable this recovers the original section. Evaluation gives the
plugged term over the substituted endpoints.

Replacements on extended contexts have identity and composition.
For [semantic substitution](../../SquareKit/Internal/Cubical/SmoothCodeFunctionChange.lean)
use a replacement over the lift of a typed prefix substitution. Pull
the assigned bodies through the inverse comparison of the two raw
contexts and abstract them. Uncurrying recovers the assigned maps.
The forward comparison preserves the argument by both projections,
so the comparison of whole bodies gives equality on application.
[The test](../../Examples/SmoothCodeFunction.lean) changes the domain
from Flat B to Flat (Flat C) and replaces a function variable by
code-refl on the box of the fresh variable. Application computes on
the diagonal, including the result type.

## Partial application of Code

In `CrispIdentity.agda`, encode transports code-refl in the family
`Code u`. [Curry the pair of named matches](../../SquareKit/Internal/Cubical/SmoothPartialCode.lean)
in the ordinary function space into the local universe. At the first
endpoint u, this gives a function term over the type of u. Its
substitution and change of valuation equations hold before supplying
the second argument. Evaluation on the ordinary extension gives the
original name along the map to pairs.

[Decode this evaluation](../../SquareKit/Internal/Cubical/SmoothPartialDecode.lean)
and lift the chosen code-refl to the fiber at u. The map to pairs is
cartesian over the first endpoint and takes the new section to the
diagonal. Its change of based paths carries the whole path line.
Recovery of composition identifies transport in the evaluated family
with the inverse of the same decoder along that change.
[The test](../../Examples/SmoothPartialCode.lean) changes the first
argument with a free second endpoint and checks the recovery from
decoding this transport to the original path.

## Decode-encode at an ordinary first endpoint

The extension over the first match already gives an inverse by transport
and two recovery lines. In `CrispIdentity.agda` the source defines
decode-encode by Cubical Path induction with the first endpoint u
still ordinary. To interpret this choice,
[read the same transport backwards at reflexivity](../../SquareKit/Internal/Cubical/SmoothBasedComparison.lean),
map it by decode and compose with the decode-refl line extending
the box-path computation. Keep the complete composition square.

[Apply induction](../../SquareKit/Internal/Cubical/SmoothOrdinaryRecovery.lean)
over the display of pairs with the diagonal section. The datum reads
as the composite above. The induction supplies the right recovery and
its computation at reflexivity. The forward map, the inverse and the
left recovery stay unchanged. No equality with the earlier right
recovery is asserted. The restriction below carries the new choice
through the based context.

[The client](../../Examples/SmoothOrdinaryRecovery.lean) reads the
computation at a free ordinary endpoint and checks the center of
the internal equivalence. The center contains the encoder and the
line from the new induction.

## Ordinary induction through both boxes

[Restrict a changed right homotopy](../../SquareKit/Internal/Cubical/SmoothRightRestriction.lean)
along a target pullback when the original inverse data already restrict.
The forward and inverse maps fix its starting endpoint, so the new
line lifts with that endpoint and the identity as its other endpoint.
Keep the old left homotopy on the smaller display.

[Apply this twice](../../SquareKit/Internal/Cubical/SmoothOrdinaryBoxes.lean)
to the named decoder, first over the first box and then at both
boxes. The resulting reflexive comparison has the original decoder,
encoder, left recovery and computation at reflexivity. Its right
recovery maps to the ordinary induction line. At reflexivity the
induction square starts at that line and ends at the specified
composite, whose decode-refl edge reads the fixed branch computation.

[Change the type](../../Examples/SmoothOrdinaryBoxes.lean) and read
these edges again. Restriction along a further type change agrees
with specialization at the composite by pullback uniqueness. All
these comparisons start from one ordinary induction. They give no
equality with the right line from a separate based induction.

## Substituting ordinary paths and codes

[One grammar](../../SquareKit/Internal/Cubical/SmoothOrdinaryTerm.lean)
admits ordinary variables and reflexivity in two sorts over a common
pair of ordinary Flat endpoints. Encode and decode switch sorts and
can nest. An assignment supplies a term for each variable in both
sorts, checking both endpoints after prefix substitution. The older
Code terms embed, with substitution for assignments agreeing on
their images. This layer has no rule promoting an ordinary path to
a crisp argument.

[Interpret both sorts](../../SquareKit/Internal/Cubical/SmoothOrdinaryEvaluation.lean)
at the same named decoder and ordinary induction. Code-refl uses the
decoder's section. Ordinary reflexivity uses the point of the induction.
Encode and decode act by the two maps. For an ordinary path term,
[lift its evaluation](../../SquareKit/Internal/Cubical/SmoothOrdinaryTransport.lean)
through the change of based paths for its own first endpoint. The
second endpoint supplies the other projection of the lift. This
recovers the path line and computes the interpreted encoder by
transport of code-refl in the partially applied family.

[The recovery laws](../../SquareKit/Internal/Cubical/SmoothOrdinarySubstitution.lean)
compare each round trip with its input and retain the entire line
under substitution. [The client](../../Examples/SmoothOrdinaryTerm.lean)
changes the type and first endpoint, replacing the code variable by
an encoding and the path variable by a decoding. The second endpoint
stays free. A second substitution closes both on the diagonal. The
maps and recovery lines agree with pasted substitution, and at
reflexivity the induction computes at the chosen composite.

## Boxed crisp paths in ordinary terms

[Mixed assignments](../../SquareKit/Internal/Cubical/SmoothMixedTerm.lean)
add one reserved Code variable at the boxed boundary of each crisp
path variable. The image of that slot must be the box of the image
in the crisp path assignment. This equation survives composition.
Ordinary variables can use any well-typed replacement, including
a decoding of such a box.

[The joint valuation](../../SquareKit/Internal/Cubical/SmoothMixedEvaluation.lean)
uses both named units on the crisp component. Decoding a box reads
the fixed branch and its Code recovery reads the crisp recovery line
through the outer unit. Substituting either sort of ordinary term
preserves its value and whole recovery line when acting on both
components together.

[The open example](../../Examples/SmoothMixedTerm.lean) changes type,
replaces an ordinary code by a boxed crisp path and an ordinary path
by the decoding of a free ordinary code. It then collapses both
endpoints and sends the crisp path to reflexivity. The exclusion of
ordinary variables and encodings from the reserved slots concerns
syntax. Their interpretations need not be distinct.

## Computed branches under a crisp binder

[Ordinary substitution](../../SquareKit/Internal/Cubical/SmoothOrdinaryScope.lean)
lifts through both zones. For an assignment whose images already
mention the new variable, plug its argument into every image. This
gives the same expression as applying the assignment first and then
plugging the changed argument.

[Read the branch](../../SquareKit/Internal/Cubical/SmoothOrdinaryBranch.lean)
in the extended crisp context. Compare both its map and its recovery
line along the map of raw pullbacks. A valid assignment gives valid
inputs in the original presentation via the inverse map.

[The match](../../SquareKit/Internal/Cubical/SmoothOrdinaryMatch.lean)
uses a Code motive over the new ordinary endpoint. Its branch can
use nested encoders and decoders. Feed its evaluated map to the
existing eliminator as one variable at the inferred branch boundary.
The typing derivation supplies the conversion to the motive at the
boxed fresh variable. This constructs a run and computes its result
on a box. Runs before and after substitution use the same rule.

[The example](../../Examples/SmoothOrdinaryBranch.lean) computes
`encode (decode c)` for `c : Code (box x) v` with fresh crisp `x`
and free ordinary `v`. A second substitution replaces `c` by
`encode p`. Both orders of plugging and replacing agree, including
on recovery lines. The round trip itself still needs its homotopy.

## Remaining source work

Code and code-refl are interpreted judgments over typed arguments.
The dependent parameter in `carry_code` is a semantic section.
General dependent contexts and conversion, abstraction beyond the one
Code-valued binder, general path operations, nested elimination beyond this grammar and
preservation for the remaining selected source terms are open.
Compare the induction clients by specializing one generic construction
through the first crisp binder and universe parameter. Track the
chosen Family, recentering and computation lines through those
substitutions. The pair results do not identify independently selected
local extensions.
No BranchChart, ordinary inductive J or resizing is used. Ordinary
Code and Truth stay at u+1 and u+2. This gives no finite slice or
quotient comparison for #746 or #747 and no properness result for #724.
