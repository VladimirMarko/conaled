# Finite-subobject semantics and source obligations

The semantic foundation tracked by [#813](https://github.com/VladimirMarko/conaled/issues/813)
supports the constructive finite-subobject argument in
[#746](https://github.com/VladimirMarko/conaled/issues/746). It supplies sheaf
operations and their laws. The source-constructor checkpoint [#814](https://github.com/VladimirMarko/conaled/issues/814)
is published in `68a9265964902bb69a21330c3a76d5a454594d95`. Work on #746 now
adds local-logic and finite-object source rules. Local finite-presentation
witnesses and the final finiteness derivation remain obligations.

The reference request used commit
`f2ff5bece27786523d97863f225f0100f594c804`. This assessment started at
`251b0bab138f55e8d93d2afdf01f23d4bcccf393`. The
[retained request](../history/myers/conaled-requirements-2026-12-05.md) and
[#806](https://github.com/VladimirMarko/conaled/issues/806) distinguish the old
source pin from current delivered capabilities and request-level acceptance.

## Design assessment

Three independent assessors inspected the shared
[brief](finite-subobject-design/brief.md) before seeing other assessments:
[foundations](finite-subobject-design/foundations.md),
[implementation](finite-subobject-design/implementation.md) and
[alternatives](finite-subobject-design/alternatives.md). They inspected source
and paper arguments; none ran a Lean probe. Their initial reports are retained.
Only the brief's temporary output location was normalized for publication.
The [source follow-up](finite-subobject-design/source-followup.md) records a
later foundations assessment after exposure to the coordinator's decision and
new semantic helpers. These assessments do not replace implementation review.

All three recommend reusing closed predicates and local images beneath a bounded
source fragment. The current regular syntax does not express the required
dependent finite-presentation witnesses. At the time of that assessment, contextual Id/J models did not
provide the required sheaf interpreter. Extending either interface
without checking those obligations would conceal work rather than discharge it.

The implementation retains existing source/model clients and adds semantic
modules and explicit source extensions. It uses closed bottom and disjunction, restriction-sensitive implication
and quantification, and actual sheaf pullback squares. It derives equality
decisions from locally supplied constant labels and transfers them to subtype
inhabitants. It never assumes decidable predicate membership.

The open representation choice concerns the source witness types. The proposed
bounded presentation is a natural bound, a predicate on its ordinal and a
surjection from the predicate's subtype. Normalizing an arbitrary subfinite span
requires a constructive image-factorization argument. Embedding fibers are
propositions, so their truncated witnesses can be eliminated back into those
fibers. This comparison must be a source derivation, not a primitive rule or a
model field asserting the result. The predicate-code and truncation constructions
below establish semantic prerequisites, not that derivation.

## Public constructions

| Module | Contract and public declarations |
| --- | --- |
| [SheafPredicate](../../SquareKit/SheafPredicate.lean) | `bottom`, `join`, `implication` have closure proofs `bottom_closed`, `join_closed`, `implication_closed`. `join_le` and `implication_adjunction` give the logical universal properties. `sheafify_preimage`, `bottom_preimage`, `join_preimage`, `implication_preimage` prove substitution. `subtype`, `inclusion`, `lift`, `subtype_pullback` construct actual subtype displays and pullback squares; `subtype_image` recovers proposition inhabitance. |
| [SheafQuantifier](../../SquareKit/SheafQuantifier.lean) | `all` tests all restricted fiber sections. `all_adjunction`, `all_closed`, `all_identity`, `all_comp`, `all_beck_chevalley` prove its universal property, closure and substitution laws. |
| [SheafTruncation](../../SquareKit/SheafTruncation.lean) | `predicate`, `object`, `projection`, `intro` construct local truncation. `rec` eliminates into a display with injective section maps; `rec_projection`, `rec_beta`, `rec_unique` state its laws. `predicate_pullback`, `comparison_pullback`, `intro_natural`, `rec_natural` supply actual base change and naturality. |
| [SheafDecidableEquality](../../SquareKit/SheafDecidableEquality.lean) | `equality`, `inequality`, `unequal_means_empty`, `equality_inf_inequality` fix the internal meanings. `of_constant_labels` constructs `DecidableEquality`. `of_embedding` and `subtype_decidable` prove inheritance. `DecidableOver`, `over_pullback`, `subtype_over`, `proposition_over` give the fiberwise results; `equalizer_or_different` applies the decision to maps. |
| [SmoothFiniteObject](../../SquareKit/SmoothFiniteObject.lean) | `finiteOrdinal`, `finiteLabel` and `finiteOrdinal_decidableEquality` supply fixed ordinals. `finiteFamily_decidableOver`, `finiteSubfamily_decidableOver`, `finiteZero_section_empty`, `finiteOne_subsingleton` cover parameterized and boundary cases. `naturalObject`, `ordinalElements`, `ordinalBound`, `boundedFamily` construct variable bounds; `boundedFamily_decidableOver` and `boundedSubtype_decidableOver` prove their decisions. |
| [SheafPredicateCode](../../SquareKit/SheafPredicateCode.lean) | `codes`, `truth`, `decode`, `classify`, `decode_classify`, `classify_preimage` supply the actual classifier interpretation. `predicateFamily`, `collect`, `evaluation`, `holds`, `holds_collect` give dependent predicate codes and recovery. `predicateFamily_substitution`, `evaluation_substitution`, `holds_substitution`, `collect_substitution` prove their base-change laws. |

The logical modules retain independent site-object, site-arrow and section
universes. Predicate codes use `Sheaf J (Type (max u v))`, the universe of the
actual classifier. The smooth site has Type 0 objects and arrows, so its finite
objects and classifier both have Type 0 sections. The category containing those
sheaves lives in a larger universe; that does not raise their section universe.
`Examples.SheafComprehensionSource.smoothPredicateCodes` checks this specialization.
Universe lifting into a larger section universe remains explicit; it supplies
no resizing rule.

`DecidableOver p` tests pairs of sections with the same parameter. It imposes
no equality decision on the parameter sheaf. `over_pullback` accepts an actual
pullback square for any parameter map. The universal ordinal display is obtained
from the map `(Σ n, Fin n) → Nat` by constant sheafification. Its pullback along
an arbitrary natural-bound section permits locally varying ranks. `finiteNumeralIso` compares the indexed source family with each fixed-n
presentation, and `finiteNumeralIso_projection` preserves its parameter map.

## Checked controls and statement review

[SmoothFiniteSubobject](../../Examples/SmoothFiniteSubobject.lean) uses the public
constructions for arbitrary proposition inhabitants, empty subtypes, arbitrary
parameters and parameter pullbacks. The disconnected clutching transition has
an exhaustive local equality/inequality decision. Its inequality predicate is
not top: at a negative real point the transition equals the identity label.
Together with the retained nonconstant-transition theorem, this separates
internal inequality from inequality of whole maps.

The checked declarations are `proposition_inhabitants`, `empty_subtype`,
`arbitrary_parameter_subtype`, `arbitrary_parameter_substitution`,
`parameter_projection_substitution`, `parameter_projection_not_injective`,
`disconnected_decision` and `disconnected_not_everywhere_different`.

[SheafPredicateInterpretation](../../Examples/SheafPredicateInterpretation.lean)
checks a singleton predicate-code context, decoding after substitution,
inhabitance recovery, permitted proposition-target truncation elimination and
its actual pullback square. It also exposes the empty-stage meaning of falsehood
and the all-restrictions meaning of universal quantification.

The corresponding declarations are `singleton_code`,
`singleton_code_substitution`, `singleton_code_inhabitants`,
`proposition_truncation_beta`, `proposition_truncation_pullback`,
`empty_stage_truth` and `universal_condition`.

Statement review distinguishes three facts. Equality of existing subtype
inhabitants can be decided locally. Membership in the arbitrary predicate is not
decided. A truncated witness is a local image and need not have a global section.
The truncation eliminator's injectivity hypothesis concerns the target display;
it is not a choice principle for arbitrary targets. Its naturality follows from
uniqueness over that display, so it needs no chosen agreement of witness branches.

The source equality decision inhabits a proposition-valued local disjunction.
[The decision-object comparison](sheaf-decision-comparison.md) constructs its
actual sheaf coproduct comparison, including both inverse maps, injections,
uniform dependent functions and contextual stability. This matches the
equality-or-negation data in the retained Agda `Discrete` definition within the
selected Type-valued sheaf model. The source operation's evaluated value is the
logical image of the constructed actual decision. The complete original
`ProperlyFinite` comparison still needs the source argument and enumerable
witness comparison; this semantic bridge does not certify Agda integration.

These controls do not establish proper finiteness or DP compactness. The exact
Myers definitions and Lemma 6.1.5 remain the source target, as documented in the
retained request. The prior real-line diagonal control in
[the properness comparison](myers-properness-comparison.md) remains applicable.

Local-logic contextual substitution now retains the stable proposition,
predicate-code, truncation, Pi and Sigma source fragments. The
`LocalLogic.Reindexing` rules cover falsehood and disjunction formation,
both injections, and proposition-target elimination. The checked sheaf
applications `SheafLocalLogicReindex.source_eliminate_substitution` and
`source_false_eliminate_substitution` use the source derivations under arbitrary
parameter maps. The structural helper `reindexComparison` and its projection
and family-substitution laws derive from the existing comprehension laws;
they add no model assumptions.

## Remaining work

1. Admit the bounded source constructors, universe levels and substitution,
   including local finite witnesses and proposition-target truncation elimination.
2. Interpret that syntax with explicit small/large comparisons and construct the
   predicate-code witness display. Prove the finite-span normal-form comparison.
3. Derive subfinite implies properly finite, then apply it to arbitrary subtypes
   of finite objects. Supply the source/interpretation/target-theorem table.
4. Complete #747's quotient-identity comparison and #748's independent scalar
   decision. Use #807 for integrated request acceptance; #813 alone fulfills no
   requirement row in #806.

Validation of this foundation uses the exact-candidate integrated build and
exhaustive axiom audit, plus independent Standards and Spec review. Publication
receipts belong in #813; none of the design reports is an acceptance receipt.

## Source-constructor interpretation in progress

The existing guarded contextual language supplies raw source expressions and
proof derivations independently of a semantic model. The sheaf interpretation
now constructs its structural operations and contextual identity eliminator.
For this set-valued model, the reflexive inclusion is an isomorphism; pullback
along a telescope preserves that property. Extending sections along its inverse
constructs J and proves computation and substitution. This recovers the existing
Sigma source theory without introducing a second dependent-sum language.

| Source or semantic contract | Public declarations | Checked use |
| --- | --- | --- |
| Closed propositions and identity families | `SplitSheaf.proofFamily`, `proofTotalIso`, `proofType`, `identityPredicate`, `identityType`, `identityType_sub` | `SheafComprehensionSource.source_variable` uses the guarded comprehension derivation in arbitrary sheaf contexts. |
| Contextual Id/J interpretation | `SplitSheaf.structuralModel`, `rootIso`, `rootTailIso`, `contextualJ`, `contextualJ_beta`, `contextualJ_sub`, `model` | The existing `Sigma.model` accepts this model directly. |
| Stable dependent sums | `SplitSheaf.sigmaFamily`, `sigmaTotalIso`, `sigma`, `sigma_sub`, `sigmaCapability`, `sigmaStable` | Reassociation gives the total-space sheaf certificate and both inverse laws; formation and packing commute definitionally with substitution. |
| Dependent functions | `DependentJudgments.Pi.Capability`, `Stable`, `theory`, `model`, `interpret`, `betaDerivation`, `substitute`, `reduct`; `SplitSheaf.piCapability`, `piStable` | `source_function_beta` interprets the source computation derivation with arbitrary dependent result families. |
| Restricted truncation | `SplitSheaf.IsProposition`, `trunc`, `truncIntro`, `truncRec`, `truncRec_beta`, `trunc_sub`, `truncIntro_natural`, `truncRecMap_natural`; `DependentJudgments.Truncation.theory`, `model`, `interpret`, `betaDerivation`, `eliminate_not_proposition` | `source_truncation_beta` and `arbitrary_proposition_source_beta` retain the proposition guard without assuming its truth or decidability. |
| Predicate-code source | `DependentJudgments.PredicateCode.Capability`, `theory`, `model`, `interpret`, `collectBetaDerivation`, `substitute`, `reduct`; `SplitSheaf.predicateCodeCapability` | The source collection operation takes a dependent source family, and decoding its result gives that family's truncation. |
| Typed code semantics | `SplitSheaf.predicateCodes`, `holdsType`, `collectType`, `holdsType_collect`, `holdsType_proposition`, `holdsType_sub`, `collectType_sub` | `collected_family_truth` checks the local-inhabitation meaning; it is not a global witness selector. |
| Source proposition recognition | `Proposition.isPropType`, `Capability`, `theory`, `Authoring.recognize`, `Authoring.recover`, `recoveryDerivation`; `SplitSheaf.propositionCapability` | `source_proposition_recovery` interprets recovery from truncation using a pairwise identity term. The source proof derives the proposition guard before elimination. |
| Contextual function stability | `Pi.Reindexing.theory`, `model`, `retain`, `retainStableSigma`, `piSubDerivation`, `lamSubDerivation` | `source_function_substitution` interprets abstraction under arbitrary sheaf maps. The original Pi theory and stable Sigma rules are retained. |
| Contextual truncation stability | `Truncation.Stable`, `comparison`, `Reindexing.theory`, `retainStablePi`, `eliminateSubDerivation`; `SplitSheaf.truncStable` | `SheafTruncationReindex.source_eliminate_substitution` checks restricted elimination after an arbitrary parameter map. Family comparisons align the actual domains and branch types. The retained Pi fragment includes stable Sigma. |
| Contextual predicate-code stability | `PredicateCode.Stable`, `Reindexing.theory`, `retainStableTruncation`, `collectSubDerivation`, `holdsSubDerivation`; `SplitSheaf.predicateCodeStable` | `SheafPredicateCodeReindex.source_collect_substitution` and `source_holds_substitution` interpret collection and decoding after arbitrary base change, retaining the code-family transport and stable truncation/Pi/Sigma laws. |
| Contextual proposition-witness stability | `Proposition.duplicate_sub`, `body_sub`, `isPropType_sub`, `Stable`, `Reindexing.theory`, `retainStablePredicateCode`, `witnessSubDerivation`; `SplitSheaf.propositionStable` | `SheafPropositionReindex.source_witness_substitution` checks the source witness after arbitrary parameter substitution. Pairwise-identity type stability is derived from existing Pi and comprehension laws. |
| Local disjunction and falsehood | `SplitSheaf.localOr`, `localOrEliminate`, `localOr_sub`, `localOrEliminateMap_natural`, `falseType`, `falseEliminate`, `falseMap`, `falseMap_comp`, `falseEliminateMap_natural`, `localOrFalseIso` | `arbitraryPropositionOrFalse` checks recovery of an arbitrary closed proposition; `arbitrary_proposition_false_naturality` checks its falsehood eliminator after any base change. `LocalLogic.theory` and `model` admit guarded formation and restricted elimination, retaining `IndexedBase` by reduct; `SheafLocalLogic.source_join_beta` checks a source computation law. `LocalLogic.Reindexing` retains the stable proposition fragment and supplies formation, injection and elimination substitution; `SheafLocalLogicReindex.source_eliminate_substitution` and `source_false_eliminate_substitution` check arbitrary parameter maps. |
| Indexed finite families | `IndexedBase.theory`, `model`, `fiberSubDerivation`; `SmoothOpenSite.finiteModel`, `finiteSourceModel`, `finiteType`, `finiteTypeIso`, `finiteNumeralIso`, `finiteType_decidableOver` | `source_finite_substitution` checks the source family rule under arbitrary parameters; `arbitraryBoundSourceIso` compares every natural-bound map with `boundedFamily`. Fixed-n comparison retains the projection. |
| Finite equality and boundaries | `Finite.Capability`, `theory`, `decisionDerivation`; `SplitSheaf.equalityDecision`, `equalityDecision_natural`; `SmoothOpenSite.finiteZeroFalse`, `finiteOnePoint`, `finiteOne_proposition`, `finiteCapability`, `finiteLogicModel` | `SheafFiniteSource.source_finite_decision` interprets the guarded decision for any natural-bound term and two inhabitants. The target is local disjunction of identity and all-restriction implication to closed falsehood. Membership is unrestricted; identity propositionhood is scoped to finite fibers. |
| Finite contextual stability | `Finite.Stable`, `decisionType_sub`, `numeralFiber_sub`, `Reindexing.theory`, `retainStableLocalLogic`; `SmoothOpenSite.finiteStable` | `SheafFiniteReindex.source_decision_substitution` and `source_zero_substitution` interpret source substitution under arbitrary parameter maps. Numeral-fiber and decision-family comparisons derive from existing structural laws. |
| Actual decision-object comparison | `SplitSheaf.sumLocalOrIso`, `sumMap_pullback`, `decisionFamilyIso`, `discreteComparison`, `discreteWitness_natural`; `SplitFunctionDiagram.piMap`, `piIso` | `Examples.SheafDiscrete` checks arbitrary bounds and parameter maps, arbitrary propositions, the empty subtype, disconnected Boolean-permutation labels, and evaluation of the finite source operation. Both directions and identity/composite base changes are retained. See the [checkpoint definition and comparison](sheaf-decision-comparison.md). |
| Explicit universe lifting | `SheafUniverse.up`, `map`, `predicate`, `predicate_closed`, `predicate_preimage`, `predicate_sheafify`, `predicate_image`, `downPredicate`, `downPredicate_up`, `up_downPredicate`, `downPredicate_closed` | `lifted_finite_image` checks preservation of local existential images. `smoothPredicateCodes` fixes the actual smooth classifier section universe. |

The structural model uses source carrier universe `max u v (w + 1)` for a site
with object universe `u`, arrow universe `v`, and section universe `w`. Its
contexts are sheaves, families have sheaf total spaces, and terms are natural
sections. ULift aligns the contextual interface's carrier levels. Dependent
functions and predicate codes currently specialize sections to `Type (max u v)`,
matching their existing sheaf constructions. Universe lifting preserves and
reflects closed predicates on the lifted object; it is not a general source
universe or a resizing operation.

Each source extension retains its preceding interpreter by an exact reduct.
Its rules are proved from the relevant constructor capability, whose sheaf
instance is constructed separately. No source rule or model field asserts the
finite-subobject theorem, the span normal-form comparison, or proper finiteness.
Source substitution in these guarded theories is simultaneous substitution of
raw schematic expressions. Semantic change of context has its own stated laws;
the two obligations must remain distinct in the final finite derivation.

The remaining contextual source stability laws, source embedding-fiber proofs,
the original finiteness definitions, normalization of arbitrary-domain subfinite
spans, and the final application to #724 remain unfinished. These constructor
results do not discharge #746, #747, #806 R1, or the integrated acceptance gate
#807. The new local-logic and finite rules have focused checks; they still need
exact-candidate integrated validation and independent review before publication.

The [logical-source synthesis](finite-subobject-design/logical/synthesis.md)
retains the constructor/proposition assessment, its three reports, their disclosed
exposure limits and the ordered proof obligations. The published #814 checkpoint
passed all 4,903 modules, the exhaustive permitted-axiom audit, and both independent
reviews. Its [delivery receipt](https://github.com/VladimirMarko/conaled/issues/814#issuecomment-7564558845)
records the exact base, candidate, published tree and dependency identities.

The proposition extension adds an explicit requirement that dependent functions
with proposition-valued fibers form a proposition. Its sheaf instance proves
this requirement by equality of natural sections. The shared identity/J
interface gains no setness or function-extensionality requirement. The fixed
finite ordinal comparison `ordinal_constant_pullback` identifies `Fin n` with
the fiber of the universal finite display over the constant bound `n`.
