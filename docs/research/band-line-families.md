# Band scalar lines and Plücker families

Issue [#787](https://github.com/VladimirMarko/conaled/issues/787) constructs
rank-one scalar sheaves and the rank-two, four-label family theorem under
#738/#743. The [published result](https://github.com/VladimirMarko/conaled/issues/787#issuecomment-7448523063)
includes independent reviews and exhaustive validation. The
[ordered construction](#ordered-families-of-arbitrary-rank) extends
classification to arbitrary ranks on finite labelled grounds.

## Scalar lines and exact nullity

`BandScalarSheaf.Action` consists of a sheaf of sets, zero, scalar action,
pointed action laws and restriction compatibility. The space, scalars and
carrier have independent universes. `Action.Hom` retains every natural pointed
scalar-equivariant map, including zero and multiplication by a nonunit.

`Frame L U` is an equivariant equivalence on every subopen of `U`, natural
under restriction. `Frame.existsUnique_unit` recovers the unique unit relating
two frames. `Frame.null_iff` proves invariance of arbitrary finite multisets,
including multiplicities, by multiplication by this unit and its inverse.
The proofs require neither cancellation nor fusion.

`BandLine.Line` adds local frames as its only primitive property. Its carrier
has no multiplication or chosen global unit. Lines and all linear maps form a
category; their isomorphisms use the ordinary categorical definition.
`Line.Null` is derived from null coefficient multisets on frame neighborhoods.
`null_iff_frame`, `null_restrict` and `null_of_cover` prove exact recovery,
restriction and cover locality. `map_null` proves preservation by every line
map, and `null_iff_iso` proves reflection by isomorphisms. Negative sections
and their uniqueness follow from the negative scalar unit. The line and
geometry comparisons use a common universe; the underlying action interfaces
retain their independent universes.

## Tensor, dual and scalar extension

`BandScalarSheaf.Pairing` is a natural pairing into an arbitrary pointed scalar
action sheaf, separately pointed and scalar-equivariant. Its balancing law is
derived. Product transition units construct the tensor line. Local extensions
and all-map gluing give `Line.tensorUniversal`; local pure tensors prove
uniqueness. `tensorLift_pair` and `tensor_hom_ext` expose both parts of this
universal property. The target need not be a line or carry a null predicate.

`NullCompatible` specifies restriction and neighborhood locality of a target
null predicate, together with nullity of a null scalar multiset acting on any
section. Every line satisfies these conditions. `map_null_action` and
`tensorNullUniversal` prove the additional null-preserving universal property
for precisely this target class. There is no claim about unconstructed
arbitrary ordered-blue modules.

Tensor maps retain all line maps. Units, symmetry and associativity have
pure-section formulas; naturality, triangle, pentagon and hexagon are proved
as equalities of linear maps. Inverse transitions construct `Line.dual`.
`dualEvaluation` and `dualCoevaluation` have local scalar formulas and both
triangle equations. `dualFunctor` is contravariant on all maps, with explicit
zero, scalar and composition laws. `inverseComparisonToDual` identifies any
constructed inverse line with the dual, and `dual_hom_ext` detects maps by
evaluation.

`ScalarMap` contains an actual continuous map and a natural scalar morphism
to the direct image. Intrinsic band-space maps provide such maps. Pulling back
unit transitions constructs the scalar extension of a line. `Semilinear`
states its pointed, restriction and scalar laws explicitly;
`Line.pullbackUniversal` proves factorization and uniqueness against every
pointed scalar-action target. `pullbackId` and `pullbackComp` have section
formulas and all identity/composition coherence laws.

`pullbackSection_null` and `pullback_generates` preserve exact nullity and
local generation. `IsFrameSection` requires a full local frame carrying one
to the section, equivalently a unit coefficient. Nonzero coefficients alone
are insufficient. `pullbackTensor` is natural in all maps and commutes with
symmetry, associativity, units and identity/composite base changes.
`pullbackDual` preserves evaluation, is natural in all maps and has identity
and composite-base-change equations. None of these comparisons are supplied
as fields of the input line or scalar map.

Native open restriction has an actual scalar direct-image adjunction with
both section triangles. `onOpenTensorUniversal` and `tensorOnOpenIso` retain
the arbitrary-target tensor property. `pullbackOpenIso` identifies scalar
extension along the open-restriction map with native restriction, with both
section directions and all-map naturality. `pullbackOpenIso_tensor` proves that this comparison
commutes with the independently constructed native tensor restriction.
`ScalarMap.onOpen_square` proves
the scalar square on inverse-image opens. `pullbackOpenBaseChangeNatIso` and
`pullbackOpenBaseChange_preservesSections` give its natural line comparison
and its section equation on every native open.
`openSquareBaseChange_tensor_inv` proves the tensor comparison for every such
commuting scalar square, using native pure tensors and the inverse section
formula.

## Effective native and displayed descent

`LocalHom.glue` glues compatible linear maps between global action sheaves;
`glue_local`, `glue_unique` and `recover` give both recovery laws. `Cocycle`
glues compatible scalar sections with convention `e_j = t_ij e_i`, so their
coefficients satisfy `c_i = t_ij c_j`. The sheaf, scalar action and local
frames are constructed, and `Line.frameRecovery` recovers an original line
from any covering atlas of frames.

`OpenActionData` accepts arbitrary local action sheaves and transitions on
common subopens. Compatible section tuples construct its global action.
`NativeOpenActionData` accepts actual sheaves on the native cover spaces with
their restricted scalars. Its `descentEquivalence` recovers every action and
every compatible map. Its full subcategory `LineData` imposes local regularity
on the given local actions; `lineDescentEquivalence` derives a global line and
recovers all local lines and maps. Local recovery preserves and reflects exact
finite nullity. Changing local presentations by linear isomorphisms conjugates
the transitions and recovers the same descended line, without removing
noninvertible maps.

Native tensor data use the tensor of the original local lines. Their recovery
has local-component and pure-section formulas and all-map naturality. Native
pullback data use scalar extension along `ScalarMap.onOpen` on each actual
inverse-image chart. Their recovery identifies local sections with open base
change followed by local recovery. Identity and composite comparisons preserve
the semilinear units and satisfy associativity and both unit laws. Those units
determine all outgoing maps, including maps to arbitrary action targets.

Refinement uses the actual scalar map for each inclusion of opens. Its recovery
is natural in every compatible map and satisfies identity, composition,
associativity and unit laws. The comparison with restriction of the original
overlap presentation has an explicit local recovery and transition equation.
Refinement commutes with tensor and geometric pullback through derived
comparisons, with recovery squares and section equations.

`SquareKit.SheafOpenCoverDescent` proves subcanonicity of the opens topology
and joint local surjectivity of actual open covers. `nativeSiteEquivalence`
identifies native opens with the element site of the represented open, and
`nativeDisplayEquivalence` identifies their sheaves. Native restriction becomes
the actual pullback of the global display, naturally on all carrier maps.

A relative scalar display has sections exactly on supported opens. Its scalar
operations and finite nullity correspond to the native operations through the
supported-section equivalence. Independent displayed transition data define a
category of scalar-linear compatible maps. They produce genuine split-sheaf
descent data over arbitrary test sheaves mapping into cover opens. The
comparison with canonical descent is natural and recovers the original
transitions. `Action.onCarrier` transports scalar structure onto the exact
carrier chosen by the fixed-site descent inverse. Thus `fixedSiteLineEquivalence`
recovers lines and every linear map, with exact finite-null reflection. Display
reindexing alone is never used as scalar extension.

`BandLineDisplay` compares native and displayed line data through their full
map categories. `fixedSiteTensor`, `fixedSitePullbackNatIso` and
`fixedSiteRefinementNatIso` recover the tensor, geometric scalar extension and
refinement through the actual fixed-site line functor. Displayed refinement
and scalar pullback have identity/composition comparisons, associativity and
both unit laws. The refinement–tensor comparison is natural on all maps and
has a pure-section equation. The refinement–pullback comparison is natural
and preserves the semilinear units on every section. The tensor–pullback
comparison has a constructed natural data isomorphism on all compatible maps
and a recovered square. Its pure-section equation sends scalar extension of
a tensor pair to the pair of extended sections through the recovered tensor
comparison.

`refinementTensor_local` identifies every native refinement–tensor component
with the scalar-pullback tensor comparison along the actual inclusion of
opens. `NativeOpenActionData.pullbackTensorData_local` similarly identifies
every tensor–pullback component with the scalar-pullback tensor comparison
along the actual restricted geometric map. Both comparisons are natural for
all compatible maps and preserve pure-section formulas.

`Line.pullbackSquare` compares arbitrary scalar factorizations of the same
map. Its naturality, generating-unit formula, transitivity and tensor square
are proved. Pasting adjacent scalar squares and attaching scalar maps on
either side commute with the threefold composition comparison. The independent `refinementPullbackLocal` is its specialization
to the geometric map and an inclusion of opens.
`refinementPullback_local_recovery` reduces the native descent comparison
to the square between open base change and restriction along an inclusion.
`Line.restrictionInclusion_baseChange` proves the corresponding natural
isomorphism square for actual nested opens and a geometric scalar map.
`refinementPullback_local` identifies each native component with that
independently constructed scalar square. The proof evaluates the complete
natural isomorphism square before projecting to maps, then transports it
through the local recovery isomorphisms. `refinementPullback_tensor` proves
that the two composites combining native tensor, refinement and geometric
pullback agree. Its two local formulas reduce to `Line.pullbackSquare_tensor`.
`refinementPullback_tensor_display` transports this actual cube through the
native-to-display functor, retaining its three constituent maps on each side.

The separately constructed displayed comparisons are identified by their
recovery equations: `refinementTensor_coherence`, `refinementPullback_coherence`
and `pullbackTensorData_coherence`. Their section equations are
`refinementTensor_pair`, `refinementPullback_unit` and `pullbackTensorData_pair`.
This establishes the comparisons used here through the faithful fixed-site
line functor. The transported cube is not presented as a separate theorem
written solely with those independently recovered displayed constructors.

`projective_refinementPullback_tensor` checks the native cube on the genuine
nonfree projective line, refining its two affine opens by their four pairwise
intersections and pulling back along the actual zero-chart open embedding.
The displayed recovery controls below retain nonfreeness and the nonzero
product of its two generating sections.
The checked tensor–pullback section equation keeps the recovery maps explicit.
An external attempt to unfold every chosen carrier encountered elaboration
depth; the resulting proof instead uses the constructed comparison square and
the intrinsic pure-tensor formula, with no proof-limit increase.

## Universal six-section family and classification

`PluckerBandFamilies.Family` independently consists of a line, six labelled
global sections in order 12, 13, 14, 23, 24, 34, local generation by those
sections, and exact nullity of
`(p12·p34, ε p13·p24, p14·p23)` in its tensor square. Maps are linear maps
preserving every labelled section. Generation proves their uniqueness and
invertibility; neither is assumed in the map definition. Isomorphism classes
are formed only after retaining the actual objects and maps. Global common
scaling, elementwise rescaling and family isomorphism remain distinct.

`Line.frameLocus` is open and the section is a frame on that entire locus,
proved by gluing unique inverse coefficients. These loci cover exactly when
the sections generate. `BandSpace.glueOpenCover` glues arbitrary-source local
morphisms with actual overlap agreement. `BandAffineMaps.affineTargetEquiv`
identifies maps from any locally affine band space to `Spec B` with band
homomorphisms from `B` to its global sections. Both inverse laws and source
naturality are proved; no affineness of frame opens is assumed.

`BandUniverse` constructs universe lifting of bands and its explicit principal
localization comparison. `PluckerBandGeometry.Lifted` constructs the six
charts, overlaps, repeated/triple transition equations, overlap pullbacks and
locally affine glued scheme in every common universe. `GeometryPresentation`
contains primitive geometric/chart evidence. The original published geometry
and the lifted construction instantiate it independently. It does not contain
classifier, recovery or family-coherence conclusions.

For either presentation, the actual overlap units construct `universalFamily`.
Its chart frames recover the coordinate sections; the distinguished chart
section is a frame, and the tensor relation is the original scalar quadric.
Normalized tuples on the frame-locus cover construct `Family.classifier`.
`universalRecoveryIso` recovers each family with its labelled sections, and
`pullback_classifier` proves the other inverse. `classificationEquiv` and
`classificationNatIso` give natural representability on all band schemes and
all their maps in the chosen universe. `presentationComparison` is an actual
scheme isomorphism with universal-family compatibility. `liftedOriginalComparison`
identifies the universe-zero lifted geometry with the original geometry.

On a nontrivial affine band, `PrimitiveTuple` requires a null tuple with a unit
coordinate. `CommonUnit` is independently defined by one unit multiplying all
labels. `primitive_iso_iff_commonUnit` and `affineClassificationEquiv` identify
its quotient with all affine family classes, using the proved global-frame
property of affine band spectra. Coefficient-change naturality uses actual
scalar-changing pullback. Normalized chart recovery matches the existing field
row-subspace and Krasner matroid point recoveries. Trivial bands and empty
bases have a separate explicit unique-family classification.

## Discriminating applications

| Control | Checked distinction |
| --- | --- |
| Integer zero and multiplication by two | Both are line maps; two is not invertible, including after native/display descent, refinement and duality. |
| Trivial `ZMod 1`, zero divisors in `ZMod 6` | The interface admits degenerate coefficients and exact unit-scaled null reflection without cancellation. |
| Nonfusion multiset | It remains nonnull through free-line trivialization, native restriction and the displayed-section comparison. |
| Nilpotent two in `ZMod 4` | It is nonzero globally and restricts to zero on its actual empty principal open. |
| Integer tensor sections | Multiplication and reassociation recover `2·3·5 = 30`; naturality includes zero and nonunit maps. |
| Reduction modulo two | The generating sections `(1,2)` retain a generator while support changes; actual open base-change section formulas recover the vanishing of two. |
| Rational tuple `(1,1,1,1,2,1)` | Its three tensor terms are nonzero and null; replacing p24 by three is rejected. |
| Tuple `(2,3,0,0,0,0)` | Generation fails at the integer band spectrum's closed nonunit point, despite the ordinary unit-ideal calculation. |
| All-zero tuple | Rejected over nonempty nontrivial affine coefficients; accepted and classified separately for the empty/trivial case. |
| Nonlinear global permutation | Swapping integer sections one and two fixes zero but cannot be induced by a scalar-linear sheaf map: linearity forces three to equal six. No sheaf extension of the permutation is asserted. |

`BandProjectiveLine` supplies a genuine nontrivial two-chart application over
an explicitly signed free coefficient band. The affine charts glue along the
actual Laurent localization with inversion; their line frames differ by the
Laurent unit `z`. Affine chart units are constant signs. Evaluation of `z` at
two proves it cannot be a coboundary of chart units, hence `not_free` and
`classifying_not_one_chart`. The independent family `(s,t,0,0,0,0)` therefore
cannot be replaced by a global tuple classification.

The signed family `(s,t,0,0,s,t)` has exact tensor relation `(st,−ts,0)`.
`sectionS_tensor_sectionT_ne_zero` and `overlapTensorSection_ne_zero` prove
nonzeroness globally and on the actual torus. The original and tensor frames
have transitions `z` and `z²`. Pointed free/Laurent chart maps commute with
both inclusions and inversion, without claiming band-null reflection through
pointed forgetfulness. The fixed-site displayed recovery of this two-chart
line remains nonfree, and its tensor comparison retains the nonzero section
`st` (`Examples.PluckerBandFamilies.projectiveDisplay_not_free` and
`projectiveDisplayTensor_nonzero`).

## Ordered families of arbitrary rank

Fix a finite type E in the universe of the base band scheme and a natural
number r. A [family](../../Applications/Geometry/OrderedLineFamily.lean)
is a scalar line L with global sections indexed by all ordered r-tuples.
Their frame loci cover the base. Repetition gives zero and transposition
negates the section. In positive rank, for each tuple x of length r+1
and y of length r−1, take one term per position i in x. Pair the section
obtained by deleting that position with the section obtained by prepending
xᵢ to y. Apply the sign (−1)^(i+1) for zero-based i. The resulting
multiset must be null in L ⊗ L, with repeated terms retained. Rank zero
has no quadratic equations and its only section generates globally.

The [frame test](../../Applications/Geometry/OrderedLineRelations.lean)
is an equivalence for any covering family of frames. In a tensor frame
each signed pair reads as the corresponding signed product. Restriction
and locality of nullity give the two implications. The pullback tensor
comparison carries each term to the term for the pulled sections. A
section-preserving linear map is unique by generation in the source.
In the target, a generating image supplies a preimage of a local frame.
[Local bijectivity](../../Applications/Geometry/GeneratedLine.lean) then
gives invertibility, also for the original six-section construction.

On the frame locus of section j, use that section as frame. Write
pⱼ(i) for the coefficient of section i. On an overlap pⱼ(k) is a unit
and pⱼ(i) = pⱼ(k) pₖ(i). The [classifier](../../Applications/Geometry/OrderedFamilyClassifier.lean)
uses the affine target equivalence on these opens. The overlap pullback
identifies agreement of maps with exactly this change of normalization.
In reverse, the [universal line](../../Applications/Geometry/OrderedUniversalLine.lean)
uses pⱼ(k) as the gluing unit on the chart images. The same equality
glues the sections and gives the cocycle law.

[Recovery](../../Applications/Geometry/OrderedFamilyRecovery.lean)
identifies local frames by matching all coefficients, then glues the
maps. Conversely, pulling the universal sections back along a morphism
recovers its chart maps on the inverse images of the chart opens.
[`classificationNatIso`](../../Applications/Geometry/OrderedFamilyClassification.lean)
identifies the presheaf of family isomorphism classes with the represented
functor, up to universe lift. This retains labels. Ground permutations
and elementwise rescalings have not been quotiented out.

On the original four-label scheme in universe zero,
[`Six.family`](../../Applications/Geometry/OrderedFamilyQuadric.lean)
extends six sections on their given line by zero and negation.
`Six.classifier_pair` commutes with the actual geometry isomorphism.
`Six.universalIso` identifies the extension of the universal six sections
with pullback along the inverse isomorphism. The [examples](../../Examples/MatroidOrderedFamilies.lean)
retain the nonfree projective-line family and read 1, −1 and 0 in a
rational rank-three frame. There is one class on an empty base in every
rank and one class in rank zero on every base. Excessive rank forces the
base to be empty, consistent with the example over the trivial band.

## Affine points and support

For a band B and finite labels in the same universe, a
[primitive tuple](../../Applications/Matroid/PrimitivePlucker.lean)
is a strong ordered tuple with a unit coordinate or with B trivial.
These are precisely the tuples whose constant sections generate the free
line. On a nontrivial affine spectrum, every neighborhood of the prime
of nonunits is the whole space. Thus a local frame there gives a global
frame and a generating section there gives a unit pivot. In the trivial
case the spectrum is empty, so generation is vacuous even when no tuple
exists. In particular, the zero tuple works exactly over trivial bands.

[Reading a frame](../../Applications/Geometry/OrderedAffineFamilies.lean)
and applying the global sections isomorphism produces a primitive tuple.
A frame change multiplies every coordinate by one unit. Conversely such
a multiplication induces a section-preserving isomorphism. This proves
the common-unit quotient classification. Scalar extension of the free
line carries each constant section to the corresponding constant for
the image tuple, including over a trivial target.

[`affinePointEquiv`](../../Applications/Geometry/OrderedAffinePoints.lean)
composes that classification with representability. It is natural for
band homomorphisms. For a normalized tuple the classifier is exactly the
spectrum map of its chart evaluation followed by inclusion. A point
factors through chart i exactly when its i-coordinate is a unit.
[Alternating extension](../../Applications/Geometry/OrderedAffineQuadric.lean)
of six primitive coordinates agrees with this construction through the
four-label isomorphism in universe zero on nontrivial bands, the scope
of the original six-coordinate affine equivalence.

Support is the set of ordered tuples with nonzero coordinate. It descends
to the quotient and can shrink under coefficient maps. It stays unchanged
exactly when the map reflects zero on those coordinates. In the
[integer example](../../Examples/MatroidAffinePoints.lean) the 14 entry
is two. It belongs to the support, fails the pivot test and vanishes
modulo two. Doubling the whole tuple leaves a nonzero cone point without
a unit coordinate.

## Fixed-matroid realization spaces

For a matroid M on all of a finite type E, take r to be its rank and U
the ordered r-tuples whose ranges are bases. A
[fixed family](../../Applications/Geometry/RealizationFamily.lean)
is a strong ordered family in which each section indexed by U is a
global frame and every other section is zero. Both properties survive
isomorphism and pullback. The frame and zero requirements are imposed
separately, so they also give the expected vacuous conditions on the
empty base. Any chosen basis j trivializes the line, even over a
nonaffine scheme. Reading all sections in that frame identifies family
classes with normalized tuples over the global sections of the base.
A line map preserving the sections respects this normalization.

The [representing band](../../Applications/Matroid/RealizationBand.lean)
starts from the chart at j. Invert the coordinates in U simultaneously.
For each remaining coordinate impose the relation that the singleton
multiset containing it is null. This is equivalent to setting that
coordinate to zero. Localizing first reuses the existing universal
property for units and the pivot transitions. Taking the quotient
first would require transporting those denominators and establishing
the transitions again. Presenting individual inverse generators also
requires proving that their images are uniquely determined. The
quotient after localization needs just the singleton test. A change
of pivot rescales by a unit, so preserves the zero equations. Its map
on the quotient commutes with the original localization transition.

The [spectrum](../../Applications/Geometry/RealizationSpace.lean)
represents fixed family classes on arbitrary band schemes in the same
universe. The proof works for any U with j in U. Pivot isomorphisms
compose and identify the same family. The map to the ordered scheme
is the composite of the quotient spectrum map, the patch inclusion and
the chart inclusion. The quotient map is surjective on coefficients,
which suffices for monicity on spaces by the global section test for
maps to affines. The two inclusions are open immersions. Composing
with this monomorphism forgets the fixed conditions. Local closedness
would require a further result about closed immersions.

Actual vanishing matters. In the [example over the integers modulo
four](../../Examples/MatroidRealizationSpace.lean), take U to be the
unit positions of the tuple. Its 13 entry is two and its square is
zero. Every band map to a field kills this entry and all the other
nonunits in this example, so every field probe factors through the
fixed space. The original point fails the zero condition at 13.
Testing the field probes alone would give the wrong answer.

For a full-ground finite matroid the representing algebra itself is an
[idyll](matroid-coefficients.md#universal-strong-idyll). Its universal
representation classifies strong projective representations by coefficient
maps. The ambient Grassmannian still allows nonunit coordinates. The
fixed locus instead forces units or zero on every ordered tuple, and
the universal property propagates this constraint to the entire algebra.

## Completion and future comparison contracts

| #787 requirement | Definitions and proof entry points |
| --- | --- |
| 1. Intrinsic lines, all maps, exact nullity | `BandScalarSheaf.Action`, `BandLine.Line`, `Line.null_iff_frame`, `map_null`, `null_iff_iso`; frame multiplier and unique-unit results in `BandScalarSheaf`. |
| 2. Tensor, dual and scalar-changing pullback | `BandScalarSheaf.Pairing`, `Line.tensorUniversal`, `tensorNullUniversal`, `dualFunctor`, both dual triangles; `BandScalarSheaf.Semilinear`, `pullbackUniversal`, `pullbackTensor`, `pullbackDual` and their coherence laws. |
| 3. Effective all-map/section descent and display bridge | `NativeOpenActionData.descentEquivalence`, `lineDescentEquivalence`, `DisplayOpenActionData.fixedSiteLineEquivalence`; local/recovered/section equations and the native-to-display cube in `BandLineDisplay`. |
| 4. Independent six-section families | `PluckerBandFamilies.Family`, its section-preserving maps, generation-derived uniqueness/invertibility and `IsomorphismClass`. |
| 5. Actual universal line and labelled sections | `universalFamily`, chart frame/coefficient and quadric proofs in `PluckerBandFamilies`; actual chart/overlap gluing in `PluckerBandGeometry`. |
| 6. Natural arbitrary-source representability | `BandAffineMaps.affineTargetEquiv`, `BandSpace.glueOpenCover`, `Family.classifier`, `universalRecoveryIso`, `pullback_classifier`, `classificationEquiv`, `classificationNatIso`, `affineClassificationEquiv`; independently instantiated original/lifted geometry. |
| 7. Future comparison boundaries | The two contracts below specify the missing scheme, line, tensor, pullback and universal-family comparison maps, retaining ownership in #738. |

The controls are in `Examples/BandLine.lean`,
`Examples/PluckerBandFamilies.lean` and `BandProjectiveLine.lean`, with their
mathematical distinctions listed above. They include actual nonunit maps,
exact finite nullity, nonfree projective families, nonzero tensor products,
coefficient-change support loss, empty/trivial bases and genuine geometric
refinement/pullback. The full issue contract is retained in the review packet;
this table is its source index rather than a replacement specification.

The future positive ordered-blue comparison, owned by #738, must construct a
scheme functor on the precise positive geometric image of band schemes. For
each source `X`, it must give a functor from intrinsic band lines on `X` to
locally regular positive ordered-blue lines on that image. It must compare
the free line and tensor products, identify the image of `f*L` with pullback
of the image of `L` for every geometric map `f`, and prove coherence and
compatibility with the six universal sections and their relation. Positive
completion of section scalars does not by itself establish these sheaf or
global-section comparisons. Classification on arbitrary outside ordered-blue
bases is not asserted.

The ordinary comparison must additionally construct genuine geometric base
extension of band schemes. It must send a band line to an ordinary line bundle
on the extended scheme, compare tensor and scalar pullback, and recover the
ordinary universal family with its labelled sections and generating loci.
Existing local chart/order/ring diagrams and field point recovery do not supply
that global scheme functor or line comparison. These missing proofs remain
owned by #738 and are not silently absorbed into affine point agreement.

The wider #738 programme retains geometric relabelling and base extension,
the weak and perfect-idyll boundaries, universal pastures and foundations,
and regular, binary and orientable classifications.
