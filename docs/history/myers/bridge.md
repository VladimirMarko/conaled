# Where the classical and synthetic arguments meet

Checkpoint 876 supplies two distinct conclusions and part of the machinery
needed to interpret them. It never transports a general classical proper
étale presentation all the way to Myers's orbifold predicate. One proposed
transport law already fails on the unit groupoid of the real line.

The pointers below name Agda modules under `src/Orbifolds/` in the
[reference archive](README.md), with `.agda` implicit. Positive Agda results
have external acceptance in the 876 ledger unless marked as pending or
drafts. The comparison here is a reading of signatures and proof steps
against `conaled` at `67c12c19`. Neither an Agda check nor a Lean example
certifies the interpretation between the two.

## The full internal conclusion and two obstructions

`FullProperEtaleOrbifolds.Context.Presentation.Ordinary.proper-etale-completion-orbifold`
gives the full orbifold predicate on the completion of a crisp groupoid.
Its ordinary object and arrow manifolds, crystalline-étale source and
Dubuc–Penon proper anchor are **inputs**. So are the Kock field, order,
constancy, crisp identity and Flat rules, RealFlat, crisp excluded middle,
tininess of 𝔇, Flat distribution over truncation at two levels, crystalline
preservation of crisp pullbacks, covering, interval and positive-line data.
Two independent tests matter before using this result.

1. **Which properness?** For a set, `ProperCompactDecisions.Diagonal.proper-diagonal≃discrete`
   identifies DP-properness of its diagonal with decidable equality.
   A diagonal fiber is an equality proposition and its DP-compactness
   decides it. Under `KockField` and `FirstOrderKL`, the smooth scalar
   cannot have decidable equality.
   `ExternalPropernessObstruction.SmoothReals.represented-diagonal-not-DP-proper`
   survives changing both ends by equivalences commuting with the map.
   Compare the [externally proper trivial action](../../../Examples/FiniteActionPresentation.lean)
   and the [independent obstruction check](../../research/myers-properness-096-10-verification.md).
   A bridge must specify which consequence of classical properness it uses.
2. **Which infinitesimals?** In a crisp Kock field with crisp identity
   induction, `WeilFullPostulateIncompatibility.Context.incompatible`
   derives the empty type from strict order, crystalline preservation of
   crisp pullbacks, RealFlat, Weil Kock–Lawvere and tininess of all crisp
   Weil spectra. It specializes to the constructed rank-15 algebra
   of `WeilFifteenNormalForm`. Even a selective alternative needs scrutiny.
   `WeilSelectedSourceIncompatibility.Context.SelectedSource.incompatible`
   uses the displayed crisp source and evaluation, five comparisons,
   reflexivity for that algebra, units 3 and 4, pullback preservation and
   RealFlat. These hypotheses differ from tininess of 𝔇 in the completion
   theorem. Keep the [precise assumptions](../../research/myers-smooth-modal-contract.md)
   attached when changing models. Neither argument rules out all smooth
   models or establishes a contradiction from the completion theorem alone.

The archived prose also separates two questions about a changed site.
In `math/conaled.md`, “Formal Cartesian constants” restricts to nonempty
formal Cartesian stages with body-open covers. There constant presheaves
are ordinary sheaves. Taking the smooth colimit Π cube by cube yields
ΔΠ ⊣ ΔΓ, but Π identifies the two distinct constant points of the line
and fails to preserve their empty equalizer. In `math/external-models.md`,
“A de Rham obstruction” argues that on the indicated finite-Weil Cahiers
site a real-line-null sheaf can still have a non-epimorphic ΔΓ counit.
Thus even an ordinary adjunction would leave RealFlat to justify. These
arguments have no claim of a mechanized joint model.

## A reduced target that uses finite branches

The useful meeting point is a description of arrows over two small
neighborhoods. An arrow from x to y amounts to a finite label i, evidence
that x lies in the domain of branch i, and equality of its value with y.
Distinct labels may give the same endpoints, including at a fixed point.

* **Construct the branches.** In `Intensional/ProperOpenBranchCharts`,
  `Construction.At.proper-open-branch-homeomorphism` decomposes the
  restricted arrow space into the disjoint union of the actual open branch
  domains, with both endpoint diagrams. The input uses compact-preimage
  `ProperData`, local homeomorphisms of the source, continuous target,
  separation, local compactness of the product, a rectangle basis, set
  carriers, function extensionality and classical logic. After separating
  one finite fiber, closedness of the anchor excludes extra arrows on a
  smaller rectangle. The plot-based `Intensional/ProperSmoothBranchCharts`
  is pending. Lean already has [smooth branch diagrams](../../../Applications/Orbifolds/ProperLocalBranches.lean)
  and a [sheaf realization test](../../../Examples/SmoothBranchRealization.lean)
  that detects a nilpotent coordinate and its restriction.
* **Use the branches.** In `Intensional/DerivedAtlasOrbifold`,
  `Theory.Family.finite-branch-pushout-atlas-orbifold` assumes bounded
  truncation and function extensionality, a family of pointed pushout
  tests, an effective atlas with set carrier and local branch charts,
  equivalence of the actual mapping comparisons and lifting at four
  vertices. The pushout property identifies restriction along the gap
  with the mapping comparison. The four lifts give the boundary and gap
  lifts needed for descent. The resulting `ReducedOrbifold` gives locality
  for those tests and subfinite identities. In `Intensional/FiniteBranchAtlas`
  the latter means a mere presentation by a proposition over each finite
  label. Membership need not be decidable. The effective atlas already
  supplies mere representatives and an equivalence of arrows with paths.
* **Keep morphisms through descent.** For bundles with sections over a
  common cover, `SemanticBridge/CechTorsorContinuousBundleEquivalence`
  proves `Bundles.equivalence` between regular gauges and continuous maps
  of principal bundles. It uses coordinate regularity, local openness and
  explicit propositionality of openness to recover the certificates too.
  `SemanticBridge/CechTorsorMereSmoothBundleEquivalence` and
  `SemanticBridge/SheafAnchoredPrincipalBundleDescent` are pending.
  Compare [nontrivial torsor transport](../../../Examples/SmoothSourceTransport.lean)
  and [global bibundle tests](../../../Examples/SmoothNativeBibundleGlobal.lean).

## Recovering the classical stack

The strongest comparison is a mathematical argument in the archived
`math/source-interpretation.md`, under “What the reduced theory models”.
It uses classical metatheory, suitable universes and higher sheaves on a
formal Cartesian site with finite Weil algebras (a higher Cahiers model).
The argument interprets the bounded ordinary fragment, constructing
bounded truncation from the image of one universal family.

For a proper étale Lie groupoid G of finite-dimensional Hausdorff,
second-countable manifolds, write j for formal points. The report argues
that the quotient X_G of the nerve of jG has an effective atlas from
jG₀ satisfying the reduced theorem's premises for the selected small
family of Weil pullback squares. It gives a fully faithful extension E
of ordinary smooth higher stacks with restriction r. The comparisons
E([G]) ≃ X_G and r(X_G) ≃ [G] recover the quotient stack, including
isotropy and morphisms. The model argument and source dictionary remain
external. Mechanizing them would require the actual quotient, test
comparisons, descent and interpretation of the source judgments. Even
that would leave the full Myers modal and properness assumptions open.

For the converse, retain an effective manifold atlas with a represented
manifold kernel pair, local diffeomorphisms as projections and a
classically proper anchor. The Čech operations then reflect to smooth
maps and effectivity recovers the quotient. The reduced predicate alone
admits a counterexample. A countable product of formal real lines
inherits locality by limits and has a one-branch identity atlas with
propositional identities. Its tangent space at zero contains infinitely
many independent coordinate vectors. Étale lifting from a finite-dimensional
chart would give a linear isomorphism with a finite-dimensional tangent
space. The dual-number and two-direction tests ensure linearity.

A concrete continuation would take a finite action with ineffective
isotropy, identify the atlas arrow family with the **paths of the modeled
quotient** under restriction, and test a torsor without a global chart.
Then supply the mapping comparisons and four lifts for specified formal
probes, including mixed arrows, and prove the classical restriction
recovers the original arrows and their composition. A bijection at real
points cannot establish those facts. Any result using only the selected
tests must retain that restriction.

## Source interpretation and the last recoverable proofs

The [Lean two-zone model](../../research/myers-smooth-model.md) has
advanced beyond the checkpoint's comparison pin. It constructs Flat/Path
exchange, including the [nontrivial loop test](../../../Examples/SmoothFlatNerve.lean),
and recovers [first-order affine KL](../../../Examples/SmoothConstantKL.lean).
`CrispIdentityFromFlatPaths` and `CrispFlatPathCoherence` show how a
uniform crisp witness can yield crisp identity induction and a coherent
comparison. Relating source binders, legal substitutions and computation
to the semantic terms is a separate [source interpretation task](https://github.com/VladimirMarko/conaled/issues/803).
The full joint assumptions above do not follow.

The Agda work on syntax has a narrower, useful recovery test. In
`SemanticBridge/OrdinaryDerivedAtlasNativeMaterializedArenaNative`,
`PullBirth`, `WithProduced` and `SinglePull` interpret a pulled frame,
a substituted term and a pull along a singleton substitution over a
fixed valid prepared base. They recover dependent data including the
chosen references and realizers. The closing comment leaves a transport
square open for moving the newly pulled frame to a different base.
Indexed matches also have reported computation limits on transports.
The separate `OrdinaryDerivedAtlasNativeReferenceKernel` has external
acceptance and its evaluator `OrdinaryDerivedAtlasNativeReferenceKernelNative`
is pending.

The archive's `excerpts/pi.tsv` indexes ten **unaccepted drafts** by
inclusive line range in the original `math/source-interpretation.md` and
SHA-256. Two reuse those kernel and evaluator names. Keep the drafts
separate from `src/`. The expanded kernel allocates references for the
domain, extended context, lifted substitution, codomain and resulting Π.
`OrdinaryDerivedAtlasNativeReferencePiOriginPaths` illustrates the remaining
problem. Reconstructing the input Π requires transporting the whole datum
along the chosen owner paths. Equality of decoded families alone loses the
selected construction and stored metadata.

### Final report after 876

The operator relayed the external agent's last progress reports. The
following work survives only in that account. The expanded kernel with
Π, application, lambda and pulled Π exhausted a 6 GiB Agda heap after
about 225 seconds. This leaves the check incomplete. Source review later
passed the imported Π reconstruction and the larger four-case comparison
with the original input. The argument used the actual Box inverse,
agreement of transport paths and induction through later extensions.

A separate reviewed proof derived both directions of slice substitution
and their inverse laws from an adjunction and four pullback universal
properties, without requiring left exactness of the left adjoint.
The agent also reported writing naturality in maps of displays in both
directions. No successful native check of these additions was reported.
For a related construction under the repository's geometric-morphism
hypotheses see [directChange](../../../SquareKit/Internal/GeometricDirectChange.lean).
The post-checkpoint code and receipts cannot be recovered.
