# Logical equality decisions and actual sheaf decisions

This comparison supplies the decision-object part of [#746](https://github.com/VladimirMarko/conaled/issues/746), tracked in [#816](https://github.com/VladimirMarko/conaled/issues/816). It preserves the local logical source operation delivered by #815 and constructs its comparison with an actual sheaf coproduct. Source finite-span normalization, the enumerable-witness comparison and the final original finiteness consequence remain separate obligations.

## Checkpoint definition

The supplied `myers-759.tar.gz` has SHA-256 `396fa41443becb9912e2a1987261333ae52cc4056751b46cdf49078abb70e1f5`. Its vendored `myers/vendor/cubical/Cubical/Relation/Nullary/Base.agda` defines:

```agda
¬_ : Type ℓ → Type ℓ
¬ A = A → ⊥

data Dec (P : Type ℓ) : Type ℓ where
  yes : ( p :   P) → Dec P
  no  : (¬p : ¬ P) → Dec P

onAllPaths : (Type ℓ → Type ℓ) → Type ℓ → Type ℓ
onAllPaths S A = (x y : A) → S (x ≡ y)

Discrete : Type ℓ → Type ℓ
Discrete = onAllPaths Dec
```

`myers/src/Orbifolds/ProperFiniteness.agda` imports this `Discrete` and uses:

```agda
record ProperlyFinite (X : Type ℓ) : Type (ℓ-suc ℓ) where
  field
    enumerable : SubfinitelyEnumerable X
    discrete : Discrete X
```

These are excerpts from the hash-identified checkpoint, not claims about another Cubical revision. The archive identity was checked when extracting them. The request assessed conaled at `f2ff5bece27786523d97863f225f0100f594c804`; [its provenance](../history/myers/README.md) records that distinction.

The comparison below interprets the equality-or-negation sum and the two dependent products in the selected Type-valued sheaf model. It does not assert that an arbitrary higher type has proposition-valued identity, identify every Cubical model with this model, or certify Agda-side integration.

## Actual displays and both maps

For proposition families `A` and `B` over `Γ`, `SplitSheaf.sumObject A B` is the categorical coproduct of their total sheaves. `sumProjection` is its induced map to `Γ`. This permits a section to use different summands locally. It is not the host sum of the two sets of global sections.

When the families are disjoint, `sumProjection_injective` proves that their coproduct is also a proposition display. Within one summand it uses propositionhood; opposite summands give closed falsehood. At an empty-covered stage, `section_eq_of_bottom` uses sheaf separation to compare sections. It does not turn empty-cover membership into host `False`.

`sumLocalOrIso` compares this display with `localOr A B`. Its forward map comes from the two logical injections. Its inverse uses the closed range of the now-monic coproduct projection. The construction proves both inverse equations, both projection equations and preservation of both injections. No decision or inhabitant is needed to construct this isomorphism: both sides can be uninhabited.

`sumMap_pullback` proves the actual base-change square for any parameter map. `sumToLogical_natural` and `sumFromLogical_substitution` prove naturality of the two comparison maps, deriving the required disjointness after substitution.

## Uniform equality decisions

For a family `E`, `negationType E` is the existing all-restriction dependent function family from `E` to closed falsehood. `decisionFamily E` is the split family recovered from the actual coproduct display of `E` and `negationType E`. When `E` is a proposition, evaluation proves disjointness and `decisionFamilyIso` gives the comparison with local disjunction.

For an arbitrary family `A` in this sheaf model, `duplicateBody A` is the identity family over the context of two generic inhabitants. `discreteType A` takes the actual decision family there and abstracts twice with Pi. `logicalDiscreteType A` abstracts the existing local logical formula in the same way. `discreteComparison` is an isomorphism of these actual families.

The uniform comparison uses `SplitFunctionDiagram.piMap` and `piIso`. A map of dependent outputs acts at every restriction and every input, preserving compatible sections. Identity, composition, lambda and unlambda laws are derived from the existing function-diagram construction. Thus the result supplies uniform maps through the two binders, not merely an equivalence between propositions saying that some decisions exist.

`discreteWitness` turns `SheafDecidableEquality.DecidableOver (p A)` into a term of `discreteType A`; its logical image is the original decision term. `discreteReindexIso`, the two comparison naturality equations, `discreteWitness_natural`, `discreteReindex_id` and `discreteReindex_comp` retain arbitrary and composed parameter substitutions.

These semantic declarations use the existing sheaf universe `Type (max u v)` and its smooth Type 0 specialization. The identity family in this selected model is proposition-valued. The source finite rule remains scoped to finite fibers, and no source rule granting sethood to arbitrary families is added. No universe resizing, membership decision or arbitrary truncated-witness choice is introduced.

## Checked uses

[SheafDiscrete](../../Examples/SheafDiscrete.lean) supplies these uses of the public constructions:

| Use | What is checked |
| --- | --- |
| `Finite.variableBound`, `variableBound_substitution` | An arbitrary natural-bound term supplies a uniform actual decision; arbitrary parameter substitution preserves it. |
| `Proposition.arbitraryPropositionDecision`, `emptyDecision` | Equality between supplied inhabitants of an arbitrary proposition or empty subtype is decidable. Neither construction decides whether the subtype is inhabited. |
| `Disconnected.actualDecision`, `actualDecision_comparison` | The punctured-line changing-label example has an actual decision whose logical image is the original equality decision. |
| `Disconnected.two_label_control` | For the Boolean permutation group, the decision exists while neither equality everywhere nor inequality everywhere holds. The two labels differ, so this is a satisfiable control for local summand choice. |
| `Source.source_decision_comparison` | Evaluation of the admitted finite source operation equals the logical image of the constructed actual decision, for an arbitrary bound and two inhabitants. The retained source-typing theorem comes from `SheafFiniteSource.source_finite_decision`. |

The common prefix for these declarations is `Examples.SheafDiscrete`. The source derivation of the full finite-subobject argument and its interpretation still have to be composed with this comparison and the enumerable-witness comparison before claiming the original `ProperlyFinite` result. Properness, DP compactness and the broader Myers theorem are not consequences of this checkpoint alone.
