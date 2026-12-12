# Smooth cubical model for the two-zone fragment

[Issue #802](https://github.com/VladimirMarko/conaled/issues/802)
implements the [selected contract](myers-flat-contexts.md). The model
uses ordinary coherent descent for covering sieves on SmoothOpenSite.
It includes the empty cover and the proper joint cover of the line.
There is no hypercompletion step.

Use B for cubical sets and P for presheaves of cubical sets on the
full smooth site. A crisp parameter is a B-object K. Ordinary parameters
are over δK in P. A filled display carries a specified lawful composition.
A local display also carries a patch with its inverse path. Use the
[raw mode actions](myers-smooth-modes.md) on contexts and
[tree elimination](myers-tree-evaluation.md) into local motives.
The [universe constructions](myers-smooth-universes.md) give the
classifying squares, specified operations and their recovery.

## Scope of the cubical argument

For the external ambient presheaf argument use
[AKGB, Definitions 4.2–4.10, Proposition 4.11 and Theorem 4.15](https://lmcs.episciences.org/14929/pdf#page=15)
in the restriction case. The generating site functors are projection
and insertion of the terminal point. Each acts with the identity on
the cube coordinate. Take their composites on words and only identity
2-cells. The specified right adjoints are identified with the right Kan
adjoints by uniqueness. In particular this argument requires no exactness
hypothesis for a left Kan extension. The comparison on constant cubical
objects includes the maps for the interval algebra, zero, endpoints
and the face lattice. Applying it to the truth pullback identifies
the exchanged full subcontext, without identifying all sieves. A
proper sieve can contain every point, as
[the line test](../../Examples/SmoothModes.lean) illustrates.

The ambient presheaf facts in this application of AKGB include the
extensional hierarchy and the Orton–Pitts setting. The two bases
are small, the mixed one being the product of the smooth and cube
categories. In the external size convention of the contract the
inaccessible bounds dominate the site, sieves and cube syntax.
For example, ordinary extensional identities are equalizers with
subsingleton fibers and the Boolean object is constant with two
values. These are facts about raw presheaves. A higher local identity
in the fragment uses the path construction below. Even the raw
constant Boolean presheaf fails the empty-cover sheaf test.

The Lean construction supplies the operations used by this fragment
directly. For the native ingredients see
[interval connectedness](../../SquareKit/Internal/Cubical/IntervalExtension.lean),
[endpoint equations](../../SquareKit/Internal/Cubical/FaceEndpoints.lean),
[faces](../../SquareKit/Internal/Cubical/FaceContexts.lean) and
[dependent faces](../../SquareKit/Internal/Cubical/DependentFaces.lean).
They apply at each smooth stage. Mixed faces have smooth naturality
by `Extent.classifier`. The map of a dependent intersection commutes
with restriction by `dependent_reindex`. `Interval.quantify_full`
tests all further smooth arrows and cube substitutions. The model
does not require a formalization of the full extensional cosmos,
a general univalence theorem or a soundness theorem for all cubical MTT.

## Judgment and construction index

In the table u is a fiber level, a the common ambient level. B and P
at a take values in Type a. Codes for u-small fibers live one level up.
Over a larger parameter take a = max (u+1) v and use the raised decoder.
For mixed levels first transport to a common level. The paper cardinal
convention adds no Lean axiom. Choices are classical and external.
For each generic choice transport along its given cartesian square.
Composition compares the transported choices. Fresh classifications
can use different coordinates or fillers.

| Judgment or client | Admitted inputs and levels | Construction and checked direction |
|---|---|---|
| Change zones and substitute | Raw contexts at a, arbitrary mode words | δ ⊣ Γ ⊣ ∇ by `constantMode` and `pointMode`. `Mode.action_append` composes adjunctions. `directChange_transpose`, `directComp_natural` and `Mode.right_paste` compare substitution into dependent right images. `right_bound` preserves u-small fibers. |
| Interval and face exchange | Either mode at a | `Tiny.exponential` and `Tiny.tiny` give the two adjunctions, lifted by `SmoothModes.Interval`. `Mode.change_square` transports `Extent.truth`. `change_endpoint` and `quantify_change` evaluate before or after exchange. |
| Composition and filling | Chosen operations at a, natural in the smooth coordinate | `Composition.toStages` gives native fillers. `Composition.recover` recovers composition. The reverse comparison `StageFilling.recover_comp` recovers far endpoints. |
| Locality and elimination | Lawful composition and uniform patch data, including empty sieves | `PatchInput.locality` compares patch existence and the two-sided unit equivalence. `extendLocal` computes on leaves. `extendRaised` and `lift_local` allow larger local motives. `restriction_contraction` contracts the whole fiber of restriction. |
| Localization in slices | Filled displays over W at a, general maps between them | `Span.equivalence` goes from the localized homotopy pullback to that of the localized span with both recovery paths. |
| Localized display | Lawfully filled tower Y → X → W with u-small Y → X at a = max (u+1) v | `Wide.reflect` compares the localized total with a u-small displayed replacement over the localized base. The forward map covers relabeling. The inverse laws are over W. |
| Local mapping types | Native display with filled constant image and local target over δK | `Mapping.forward_apply` restricts to leaves and transposes. `Mapping.comparison` gives the inverse, strict branch computation and recovery relative to leaves. `Points.left_triangle` is relative, `Flat.right_triangle` strict, `Flat.exit_natural` relative over changes of K. |
| Universe formation and lifts | Native point recovery at a = u+1. Filled and local mixed classification at a = max (u+1) v | `Points.code_recovery` checks native decoding at the point. `Wide.filled` and `Wide.localFamily` recover the chosen operations. `filledSuccessor`, `localSuccessor` and `LocalOperations.flattenCode` compare lifted displays, including two successive changes. |
| Σ, ordinary Π, crisp Π and Path | Local fibers at u. A crisp domain is raw filled over the ordinary parameter | `sigmaLocal`, `piLocal`, `piMixed` and `localPath` classify the generic constructors. `SectionSpace.product_square` and `Vertical.Along.classify` compare the substituted displays. |
| Flat, box and ordinary elimination | Local A over δK, crisp argument a section over K | `Flat.display` is LδΓA in the slice. `Flat.introMap` uses the leaf on the transposed input. `Flat.beta` computes the counit. Apply dependent tree elimination to a branch over the raw extension. |
| Crisp-dependent induction and computation | Type and varying motive at u, rules at u+1 | `Points.mixed_lift` transposes the point lift. `Crisp.on_box` computes the chosen inducer. `Crisp.witness` gives its computation line. `Crisp.both`, `ruleCode` and `computationCode` close the rules at u+1 and classify their raised displays in ambient u+2. |
| Flat of Path to Path of boxes | Arbitrary admitted crisp A and endpoints at u | `Flat.pathIso` compares raw paths. `Flat.exchange` constructs both maps and homotopies. `Exchange.reflexivity`, `on_box`, `compatible` and `inverse_compatible` compare reflexivity and counit. `Pair.wide_instance` restricts a common choice. `Pair.substitute` pastes changes. |
| Internal equivalence term | Generic pair and code at u+1 | `EquivalenceSpace.introduce` includes contraction of the entire fiber with its path. `SmoothExchangeTerm.uniform` represents the chosen forward function at classified arguments. `SmoothModeCode.exchangeRule` closes and evaluates that same term. |
| Ordinary affine scalar | Original smooth site, first-order disk, constant cube direction at Type 0 | `ConstantCube.affineIso` transports the open-site KL isomorphism in both directions. `affine_action` and `derivative` identify evaluation and derivative extraction. |

## Controls and source boundary

[The nerve test](../../Examples/SmoothFlatNerve.lean) takes the
codiscrete image of the two-element group nerve at level zero.
`observes` recovers the input at each interval value.
`nontrivial_image` rules out a based null homotopy by point
retraction, and `recoveries` tests both inverse paths. This test uses
the constructed exchange on that display. The [generic term test](../../Examples/SmoothModeCode.lean)
separately evaluates the chosen uniform witness.
[The scalar test](../../Examples/SmoothConstantKL.lean) checks
coefficients at arbitrary smooth stages and cubes and checks both
the empty and the joint cover. The comparison retains all smooth
arrows. In particular the [geometric derivative](../../SquareKit/SmoothGeometricDerivative.lean)
uses translation by the infinitesimal input. At a dual stage the
mixed scalar x + ε is an arrow by `SmoothPresentationSite.freeHomEquiv`. [Ordinary inductive identity and J](../../SquareKit/Internal/DependentJudgments/SheafModel.lean)
remain separate from cubical paths.

[Issue #803](https://github.com/VladimirMarko/conaled/issues/803)
owns the source contexts, legality and preservation theorem. This
includes rejecting an ordinary variable as a crisp argument,
relating the semantic tuples to the curried source, the nested
Code and Family matches, duplicate and its laws, crisp-dependent
idempotence, and the independent reconstruction of coherent path
exchange. Keep ordinary Code at u+1 and Truth at u+2. The Lean
terms do not give a checked Agda adapter. No result here supplies
the joint native package, a general finite-Weil clause, microlinearity,
tininess of the infinitesimal disk or internal properness.

Use the focused builds below and run `direnv exec . python3 scripts/check-candidate.py SHA`
on the exact candidate for the integrated build and exhaustive axiom
audit. The [issue receipts](https://github.com/VladimirMarko/conaled/issues/802)
give the base, candidate, publication and independent review outcomes
for Lean 4.35.0 with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

```sh
direnv exec . lake build Examples.SmoothModeWords Examples.SmoothFaceTruth Examples.SmoothWideTotal
direnv exec . lake build Examples.SmoothCrispGeneric Examples.SmoothModeCode Examples.SmoothFlatNerve
direnv exec . lake build Examples.SmoothConstantKL Examples.SmoothMappingTypes Examples.SmoothReflectSpans
```
