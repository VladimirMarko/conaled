# Original-site stackification

Issue #732 completes ordinary descent on the original Grothendieck site. It does
not replace covering families by singleton epimorphisms, and it does not assert
hyperdescent or an equivalence between the original site and the sheaf-parameter
site.

## Construction and native infrastructure

For a native category-valued pseudofunctor `F` that is a prestack, a presentation
over `X` consists of a covering sieve and native descent data on all its arrows.
A morphism is a descent morphism on the intersection of the two covering sieves.
Composition is the unique extension from a triple intersection. The pinned
Mathlib theorem `Pseudofunctor.DescentData.fullyFaithfulPullFunctor` supplies full
faithfulness under covering refinement; it needs prestackness, not effectiveness
or a nonempty indexing family. This avoids introducing a quotient of refinements.

`OriginalSiteStackification` constructs restriction, the native pseudofunctor,
and its actual strong unit. Arbitrary-family arrow gluing proves prestackness.
Flattening the covering presentations of an arbitrary descent datum gives a
covering composite family; lifting its cocycle and comparing along the covering
refinement proves effectiveness. `presentationIsStack` and
`completionEquivalence` retain arbitrary indexing universes, including empty
families. Groupoid fibers remain groupoids.

The native inventory also includes `Sites.Descent.Precoverage`,
`Sites.Equivalence`, `Sites.LeftExact`, and the existing repository
`SheafFamilyTopology`, `SheafSiteComparisonDescent`, and
`CoGrothendieckTransport`. In particular, inverse naturality squares reuse the
last module's coherent inverse comparison. Existing singleton bundle descent
alone does not prove the original-site result.

## Full reflection and universes

`OriginalSiteStackificationReflection.universalEquivalence` has actual unit
precomposition as its forward functor. Its objects are native strong
transformations; its arrows are all modifications, without invertibility
assumptions. Extension sends each presenting datum through the transformation
and glues in the target stack. Fullness glues components of a modification on
covering charts; faithfulness follows from the same local presentations. Target
postcomposition commutes with reflection through the native associator.

For `C : Type u`, `[Category.{v} C]`, and input `F` valued in `Cat.{r,w}`,
`OriginalSiteStackificationComposite.originalCompletion` first performs the
object-preserving homwise correction of #731, coherently enlarges fibers to
`Cat.{max u v r, max u v r w}`, and then completes object descent. Its public
assumptions are the original `HasSheafify (J.over X) (Type r)` and
`WEqualsLocallyBijective (Type r)` assumptions on each slice.

`OriginalSiteStackificationCompositeReflection.originalUniversalEquivalence`
reflects into every stack target in that common category universe. It does not
require the target's hom types to come from the smaller original universe.
Larger-universe sheafification and the local-bijection characterization are
derived from the native essentially-small-site transport theorems, with explicit
universe parameters. Comparing the large correction to the lifted original
correction gives a pointwise fully faithful and essentially surjective strong
transformation. Its coherent inverse identifies the two reflections. The
forward functor of the final equivalence is literally precomposition with
`originalUnit`.

The unit from the homwise-corrected prestack to its object completion is
pointwise fully faithful. The original composite unit instead has a locally
bijective actual hom-presheaf map: `originalArrowMap` is its native
slice map, and `originalHomMap` includes the explicit comparison from the
original hom presheaf. No faithfulness or fullness claim is made for an
uncorrected input. `originalRecoveryUnit` and `originalRecoveryCounit` give both
coherent round trips for an already-stack input.

## Represented bundles

The represented comparison restricts the existing groupoid and principal-bundle
pseudofunctors along `SheafGroupoid.sectionParameter`. The unit is the
restriction of the actual `Bundle.unit`; it retains all represented arrows and
isotropy. A principal bundle's local-presentation sieve is covering on the
original site: local surjectivity of its total-space projection is evaluated at
the generic section of the sheafified representable.

Original-site bundle descent is proved directly. A covering-sieve datum yields
a sheaf of anchored local fibers, which extends along the local equivalence of
parameter element-sites. Its action, principality, and local surjectivity are
derived, with a native descent recovery isomorphism. Arbitrary compatible bundle
morphisms glue through that same sheaf equivalence. This proves native
prestackness and stackness without subcanonicality, base pullbacks, nonempty
covers, or global triviality.

`OriginalSiteStackificationRepresented` derives the pointwise comparison
from actual full faithfulness and the covering local-presentation sieve.
`SheafGroupoid.OriginalSite.completionEquivalence` assembles it into a coherent
equivalence of native pseudofunctors, and `comparisonUnit` identifies the
composite with the existing regular-bundle unit as an invertible modification.
`SheafGroupoid.OriginalSite.universalEquivalence` then proves full mapping-category
reflection for that actual represented unit against every stack target in its
native universe. The concrete comparison client checks compatibility on the
same regular-bundle arrows used in #729.

The comparison concerns these restricted represented and bundle
pseudofunctors. It does not transport an arbitrary sheaf-parameter stack or its
entire universal property to the original site merely from `sectionEquiv`.

## Concrete recovery and controls

`OriginalSiteStackificationArrowRecovery` identifies every arrow at the actual
raw and normalized composite-unit images from #729 with a unique locally
constant label. These equivalences preserve composition and identify all those
arrows with the regular principal-bundle automorphisms. The theorems
`raw_stack_completed_unit` and `normalized_stack_completed_unit` commute with
the existing concrete units under their original topological-space and group
assumptions.

The retained examples use the original two-point open-set topology. They keep
the genuine joint cover, the empty cover, and the previous non-effective
corrected input data, and construct their effective images in the new output.
They also retain the original raw nonfaithfulness and normalized nonfullness
controls, noncommuting isotropy, already-stack recovery, and recovery of
arbitrary modifications. These controls do not change the topology of the
existing sheaf-parameter bundle completion.
