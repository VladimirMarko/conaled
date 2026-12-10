# Truncation introduction over its source context

[#818](https://github.com/VladimirMarko/conaled/issues/818) exposes the projection
law already required by `Truncation.Capability.intro_over` as a guarded source
rule. For arbitrary source expressions Γ and A, its only premise is `family Γ A`:

```text
comp (weaken Γ (trunc A)) (introMap A) = weaken Γ A
```

A typed substitution from Γ.A to Γ.trunc(A) does not, by its typing judgment
alone, preserve the projection to Γ. The rule supplies that equation. Its
validity proof uses the existing capability field, supplied in the actual sheaf
model by `truncIntro_projection`. No semantic field or primitive operation was
added; `comp` abbreviates the existing inherited composition operation.

Three independent design assessments examined comprehension eta, restricted
beta, naturality and alternative introduction presentations. No derivation from
the prior source rules was established. Independence and conservativity were
not proved. This admission extends the presented source theory while preserving
the existing capability-backed interpretations. It is not a claim that every
arbitrary model of the previous guarded theory extends to the new one.

## Source use

`Truncation.introOverDerivation` is the finite rule certificate;
`Truncation.introOver` applies it to arbitrary expressions and an existing family
derivation. `Truncation.Reindexing.introOverDerivation` retains the certificate
through the existing stable-theory inclusion. The existing introduction
naturality square is exported as `introSubDerivation`; expression substitution
and contextual base substitution remain different operations.

`PredicateCode.Projection.decodedProjectionDerivation` applies the law to the
normalizer's variable-index context. For C over Γ and F over Γ.C, it proves

```text
weaken (Γ.C) (holds C (collect C F)) ∘ introMap F = weaken (Γ.C) F.
```

The proof uses actual predicate-code collection beta and congruence, then the
new projection rule. It requires no proposition witness for F or chosen
inhabitant. The checked example `finiteDecodedProjectionDerivation` retains the same source proof
through the existing extensions into `Finite.Reindexing.theory`. Authors can
instantiate these finite certificates using `Derivation.instantiateRule`.

## Actual interpretation and base change

[SheafTruncationProjection](../../Examples/SheafTruncationProjection.lean)
interprets the source certificate in the actual admitted sheaf model for
arbitrary contexts and families, then extracts the morphism equation from that
evaluation. Its source naturality check admits an arbitrary sheaf map σ. The
projection-under-substitution theorem uses the interpreted projection equation
for the pulled-back family, the existing comparison projection, and introduction
naturality to verify both routes around that square.

The sheaf specialization uses Type(max u v) sections for a site with Type u
objects and arrows in universe v. It adds no resizing. Truncation elimination
still requires a proposition target; introduction projection provides neither
membership decisions nor a global choice of truncated witnesses.

This completes one source-admission obligation. The original-domain normalizer,
its inverse laws and cover transport, original Cubical embedding comparison,
internal enumerable-witness comparison and original finiteness consequence
remain with [#746](https://github.com/VladimirMarko/conaled/issues/746). This result
alone does not fulfill the Myers request or certify Agda integration.
