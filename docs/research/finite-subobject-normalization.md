# Source normalization of finite subobjects

[#829](https://github.com/VladimirMarko/conaled/issues/829) constructs a predicate-coded
normal form for a finite subobject over an arbitrary parameter context. Its inputs
are a family `A` over `Γ`, a natural-bound term `n`, a map `e : A → Fin(n)` and
the uniform open injectivity witness used by
[#828](https://github.com/VladimirMarko/conaled/issues/828). It requires no selected
finite index or decision of membership.

The request refers to `f2ff5bece27786523d97863f225f0100f594c804`.
This implementation follows #828 at `e12a3c548f7543d56a1374ecf1786abb1c519e8b`
and incorporates the documentation revision `c3c7056261646519e4f7ebf5de98f940adf15d74`.
The [preserved request](../history/myers/conaled-requirements-2026-12-05.md)
and [fulfillment tracker](https://github.com/VladimirMarko/conaled/issues/806)
retain the wider obligations.

## Construction and equality levels

Over the generic finite index, form the fiber of `e`. Reindexing the original
injectivity witness gives the exact two-Pi proposition witness for this fiber.
Collect the fiber into a predicate code and decode it to a proposition family
`H`. The normal domain is `N = Σ i : Fin(n), H(i)`.

The forward map uses `e` and its reflexive fiber witness, followed by truncation
introduction. The reverse map recovers the fiber using proposition-target
truncation elimination, then returns its original-domain coordinate. Recovery
never chooses an arbitrary preimage from a truncated witness.

Reverse after forward is a source judgmental equality. Forward after reverse is
a typed identity term: its first-coordinate path comes from the recovered fiber,
and propositionhood supplies the second-coordinate comparison. The generic
`Sigma.PathsOver.propFiberPathOver` derives this pairing argument from existing
Sigma and identity rules. Neither equality reflection nor judgmental truncation
eta is added.

## Source, interpretation and target

Source declarations below are in
[`Finite.Fiber.Normalization`](../../SquareKit/Internal/DependentJudgments/Finite/Normalization.lean),
unless another namespace is named. Interpreted declarations are in
[`Examples.SheafFiniteNormalization`](../../Examples/SheafFiniteNormalization.lean).

| Source construction or statement | Interpretation and target |
| --- | --- |
| `indexedFiberType`, `indexedFiberWitness` | `graph_eval` identifies the actual generic-index fiber; `graph_isProposition` follows from the source witness. |
| `normalCodeTerm`, `normalBodyType`, `normalDomainType` | `predicate_eval`, `body_eval`, `domain_eval` identify actual classifier collection, decoding and dependent sum. |
| `forwardMapSub`, `reverseMapSub` | `forward_sound`, `reverse_sound`, `forward_eval`, `reverse_eval` fix the native maps by evaluation of those expressions. |
| `forwardMapOver`, `reverseMapOver`, `forwardIndexSub` | `forward_projection`, `reverse_projection`, `forward_index` preserve the parameter and finite index. |
| `reverseForward` | `forward_reverse` interprets the judgmental retraction. Native composition is written in execution order. |
| `forwardReversePath` | `homotopy_sound` interprets the constructed identity term; `reverse_forward` derives the other native inverse. `normalizationIso` packages these exact maps. |
| Source-derived normalization maps | `normalizedCover_localImage`, `normalizedCover_surjective`, `normalizedCover_recovery` transport a supplied cover and recover its map. |
| Existing contextual collection, decoding and Sigma laws | `graph_sub`, `predicate_sub`, `body_sub`, `domain_sub` prove arbitrary semantic base change. `domainMap` is the canonical lift under that family equality. |
| Interpreted source index equation and both inverses | `forward_sub`, `reverse_sub` prove both map squares for arbitrary parameter maps and any valid pulled injectivity witness. |

The last two rows concern actual change of context in the sheaf model. They are
not raw-variable substitution identities. They do not assert source judgmental
naturality of the entire selected identity-term witness. That stronger
whole-witness obligation remains with #746.

## Reuse and controls

[`Proposition.Normalization`](../../SquareKit/Internal/DependentJudgments/Proposition/Normalization.lean)
provides collection, decoded recovery, projection, beta and an encoding-after-
recovery identity term below Finite.
[`SheafPredicateNormalization`](../../Examples/SheafPredicateNormalization.lean)
interprets its recovery and beta for arbitrary proposition families on a site.
The finite facade transports these derivations through the existing signatures;
its signature-normalization helpers remain private. No new capability asserts
the normalizer or its inverse laws.

The finite client retains these applications:

- `singletonIso` and `singleton_domain_inhabited` preserve an arbitrary closed
  proposition as membership. The hypotheses contain no membership decision.
- `emptyIso`, `empty_domain_section` and `empty_singleton_domain_inhabited`
  retain empty subobjects. In the singleton control, normalized sections exist
  exactly where the empty sieve covers.
- `ChangingLabels.label_recovered` and `labels_differ` normalize a varying label
  over the two-component finite parameter and preserve its distinct real-point
  values.
- `NoninjectiveBaseChange.controlMap_noninjective` proves that the chosen
  parameter projection forgets a binary coordinate. `maps_commute` applies both
  map squares to that projection with constructed injectivity witnesses.

## Universes and remaining scope

The source constructions retain arbitrary expression variables and ambient
premises. The generic sheaf client uses the classifier's actual section universe
`Type (max u v)` for a site with object and arrow universes `u` and `v`.
The smooth specialization has Type 0 sections, including its predicate codes.
No resizing or new universe-elimination rule is used. External Lean choices
select interpreted values already determined by expression evaluation; they
are not constructive Agda witness extraction.

This normalization does not construct the internal object of all small or large
enumerable witnesses, compare the original Cubical embedding predicate, or prove
the final original `ProperlyFinite` consequence. Those obligations remain in
[#746](https://github.com/VladimirMarko/conaled/issues/746). It also supplies no
DP compactness theorem. Final request acceptance and the separate Agda adapter
remain tracked by [#807](https://github.com/VladimirMarko/conaled/issues/807).
