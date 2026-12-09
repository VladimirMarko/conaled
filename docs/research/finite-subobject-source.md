# Finite-subobject semantics and source obligations

The semantic foundation tracked by [#813](https://github.com/VladimirMarko/conaled/issues/813)
supports the constructive finite-subobject argument in
[#746](https://github.com/VladimirMarko/conaled/issues/746). It supplies sheaf
operations and their laws. Source admission, local finite-presentation witnesses
and the final finiteness derivation remain #746 obligations.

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
dependent finite-presentation witnesses. Existing contextual Id/J models do not
already provide the required sheaf interpreter. Extending either interface
without checking those obligations would conceal work rather than discharge it.

The implementation retains existing source/model clients and adds semantic
modules. It uses closed bottom and disjunction, restriction-sensitive implication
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
actual classifier. In the smooth specialization the existing small finite
objects have Type 0 sections, while classifier sections live in Type 1. These
are distinct constructions. A source interpreter relating them needs explicit
lifting/comparison; this delivery supplies no resizing rule or Type 0 classifier.

`DecidableOver p` tests pairs of sections with the same parameter. It imposes
no equality decision on the parameter sheaf. `over_pullback` accepts an actual
pullback square for any parameter map. The universal ordinal display is obtained
from the map `(Σ n, Fin n) → Nat` by constant sheafification. Its pullback along
an arbitrary natural-bound section permits locally varying ranks. Comparison of
that display with each fixed-n presentation remains part of the source adapter.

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

These controls do not establish proper finiteness or DP compactness. The exact
Myers definitions and Lemma 6.1.5 remain the source target, as documented in the
retained request. The prior real-line diagonal control in
[the properness comparison](myers-properness-comparison.md) remains applicable.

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
