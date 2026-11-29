# Finitary monads and Lawvere theories

The construction uses native Mathlib monads on `Type u`, the existing finite-operation API, and the existing recovery of categorical models from algebras. The new category `FinitaryMonad.{u}` has native monad morphisms and requires `PreservesFilteredColimitsOfSize.{u,u}`. `FinitaryMonad.canonicalEquivalence` uses the explicit canonical free-monad functor and identifies it with `Operations.{u}` and variable/substitution-preserving maps.

## Universe and category contract

`Type u` is the category of sets at one fixed universe. Finitarity refers to filtered diagrams with object and morphism universes `u`; smaller diagram universes follow by Mathlib's universe transport. A native monad supplies operations `T.obj (ULift.{u} (Fin n))`. The lift retains the monad's carrier universe, including `n = 0`. The category instance for operations is reused from `Lawvere.Sums`. The category of monads and the category of operation structures themselves live in the larger universe required for their carriers.

An `Operations` structure is a single-sorted clone. Its existing context category has objects natural-number arities and arrows given by tuples of operations. Maps preserve variables and substitution, hence induce the chosen finite-product interpretations. The existing `Theory` API is broader: its objects need only be isomorphic to powers of a generator, and `Hom.generatorIso` is supplied data. These morphisms cannot be identified with strict clone maps by objectwise skeleton recovery alone.

`CoherentComparison.Iso` retains the chosen generator comparison in a natural isomorphism of interpretations. `homEquiv` identifies its quotient classes with maps of operations, for independently sized source and target theories. `normalize_id` and `normalize_comp` prove compatibility with identities and composition. The quotient category `QuotientTheory` retains the original theory objects; its normalization functor is fully faithful. Its composite with the canonical free-monad functor connects that quotient directly to native finitary monads. No ordinary equivalence of the unquotiented `Theory` category is asserted. The construction reuses the actual skeleton inverse, unit, counit and existing `Hom.operations` API.

## Construction and recovery

`Presentation.Free` takes the quotient of finite terms with arbitrary variables by equations instantiated with arbitrary terms. `Free.bind` substitutes representatives, and its proof of independence uses the generated congruence. The native monad laws follow from substitution laws. This construction allows variable universes different from the signature universe; the native endofunctor specializes both to `u`.

`finiteFreeEquiv` proves that finite-variable quotients recover the existing `Presentation.operations` quotient. `monadOperationsMap` adds substitution compatibility, including the universe lift. Canonical presentation encode/decode then gives `Operations.freeMonadOperationsEquiv` and the inverse clone map.

Finitarity is derived through models. Filtered colimits of finite-product-preserving functors are computed pointwise, using Mathlib's commutation of filtered colimits and finite limits in types. Existing equation/model recovery identifies their generator evaluation with the equation-model forgetful functor. Transporting the native free algebra adjunction shows that the underlying free monad preserves filtered colimits.

For a native monad, `TypeMonad.evaluation` evaluates the canonical finite-operation presentation and is an actual monad morphism. It is invertible on finite sets. `isIso_of_finite` expresses an arbitrary set as the filtered colimit of its finite subsets and transports invertibility to that set. Consequently `recoveryIso` recovers every finitary monad. `natTrans_ext_arities` and extension of clone maps prove `homEquiv`; this supplies full faithfulness, not just object recovery.

`Presentation.equationMonadEquivalence` identifies all native algebras of a presented monad with equation models. `Operations.algebraMonadEquivalence` and `modelMonadEquivalence` reuse canonical-presentation and categorical-model recovery. `Theory.modelMonadEquivalence` also reuses recovery on the original distinguished generator of a nonskeletal theory. `TypeMonad.modelAlgebraEquivalence` combines this with the native monad round trip. `algebraRestrictionIso` compares native algebra restriction with clone restriction along every monad morphism; its components act as the identity on the original carrier.

## Checked applications and limits

`Examples.LawvereFinitaryMonad` checks actual list-monad variables, repeated substitution and the empty word; integer evaluation under the involutive-negation equation; nullary zero; and the doubling homomorphism through the native algebra comparison. It also checks the arithmetic monad's finitarity and native round trip, the identity monad round trip, and absence of closed terms in the identity theory. Nullary operations are retained where present and are not introduced where absent.

`Examples.LawvereCoherentComparison` uses the existing tagged nonskeletal theory as source and target, checks normalization of composites at arity zero, and supplies a nonidentity negation comparison on the generator. The nullary constant one separates this twisted identity interpretation from the ordinary identity despite their equal underlying functors. Thus forgetting generator comparison data would change the result.

The quotient operations are noncomputable and use classical choice. No normal-form procedure, decidable word problem, or executable normalization is claimed. This is a single-sorted, finite-arity correspondence; it does not cover infinitary, dependent, or conditional theories by changing their equations into unconditional ones.

## Source contract and validation

Richard Garner's [*Lawvere theories, finitary monads and Cauchy-completion*](https://arxiv.org/pdf/1307.2963), §§2.1–2.2, 3.8, 4.1–4.4 and 5.2–5.4, supplies the comparison of mathematical conventions. In §4.1 theory morphisms preserve chosen powers and the generator strictly; the model comparison is pseudonatural. The local construction uses quotients and ordinary filtered colimits rather than implementing the paper's enriched completion.

Pinned Mathlib supplies `Monad`, `MonadHom`, Eilenberg–Moore algebras and their free adjunction, preservation of filtered colimits, finite-limit commutation in types, and the finite-subset colimit in `CategoryTheory.Presentable.Type`. The local finitarity, round-trip and full-faithfulness proofs derive their conclusions from these interfaces.

Validation covers the combined candidate through `scripts/check-candidate.py`, including the integrated build and exhaustive axiom audit. Independent Standards and Spec reviews assess the same candidate. Focused builds and statement/axiom probes supply development evidence; they do not replace those acceptance gates.
