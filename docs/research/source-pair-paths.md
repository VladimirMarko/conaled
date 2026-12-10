# Source pair paths and proposition witnesses

The source constructions tracked by [#817](https://github.com/VladimirMarko/conaled/issues/817) derive dependent-pair paths and connect the existing proposition encoding to a uniform pairwise proof. They support the finite-subobject argument under [#746](https://github.com/VladimirMarko/conaled/issues/746). They do not complete that argument or its comparison with the original Myers finiteness predicate.

## Pair paths in original Sigma

[PathAuthoring](../../SquareKit/Internal/DependentJudgments/Sigma/PathAuthoring.lean) derives the contextual path operations used by [PairPaths](../../SquareKit/Internal/DependentJudgments/Sigma/PairPaths.lean). Both use the existing `Sigma.theory`, including contextual identity elimination and dependent-sum packing/unpacking. Neither introduces a new source axiom or a model field asserting the desired pair path.

`Sigma.Tm.pairPath` takes a path `p : a = a′` and a path from transport of `b` along `p` to `b′`. It constructs a path from `(a,b)` to `(a′,b′)`. The first part lifts the base path through the dependent pair by contextual J; the second applies the fixed-first-coordinate pair constructor to the fiber path. The generic lifted base-path term retains its reflexive-root computation. This does not assert that a path obtained from an arbitrary proposition witness computes to reflexivity.

`Sigma.Tm.sigmaFirst`, `Sigma.Tm.sigmaSecond` and `Sigma.sigmaReconstruct` provide projections and reconstruction for arbitrary Sigma elements. `Sigma.Tm.propFiberPath` then constructs a path between arbitrary elements `z,w` from a path between their first coordinates and one uniform open source proof that each fiber is a proposition. The latter proof lives in the context of two generic fiber inhabitants. It is not a host `Subsingleton` premise or a separately chosen witness for each closed example.

These names have prefix `SquareKit.Internal.DependentJudgments`. The typed operations retain their source context, family and term formation premises; they do not give unrestricted meaning to untyped raw expressions.

## Exact Pi encoding

[Proposition.Pairwise](../../SquareKit/Internal/DependentJudgments/Proposition/Pairwise.lean) works in the existing `Proposition.theory`. `Tm.abstractPairwise` abstracts the open proof twice, yielding the repository's exact `Proposition.Syntax.isPropType`. `Tm.openWitness` performs the converse using the existing Pi eliminations.

`openAbstract` and `abstractOpen` prove source judgmental equalities from Pi beta and eta. They compare the source terms, not the derivation objects. `recognizePairwise` and `recoverPairwise` call the actual `Proposition.Authoring` APIs. The path consumers `Tm.propFiberPathWitness` and `Tm.propFiberPathProposition` accept respectively the exact Pi witness and the existing source proposition judgment for the fiber.

The pair-path argument remains in the weaker Sigma theory. The bridge retains it through the established theory inclusions, without requiring ordinary Sigma callers to use the whole Proposition theory.

## Derived finite-schema instantiation

`GuardedTheory.Derivation.instantiateRule` consumes a derivation of an existing finite rule schema, an environment of target expressions, and derivations of the instantiated premises. It applies existing substitution and cut. The schema is not installed as an axiom.

Signature inclusion remains separate. A caller can first retain a certificate in a stronger theory, then supply premises derivable only there, or instantiate parameters with expressions containing a target-only constructor. This separates the proved source certificate from the target's admission details. Transfer and syntax-normalization adapters remain private; existing syntax definitions and substitution lemmas are reused.

A bounded trial supported this shared instantiation operation but did not show a general decrease in authoring cost. Explicit schema metadata can make wrappers longer even when premise dispatch is shared. The implementation therefore retains typed mathematical entry points and does not migrate unrelated authoring modules.

## Checked applications

[SheafPairwiseSource](../../Examples/SheafPairwiseSource.lean) interprets the public source witness consumer in the actual admitted sheaf model. `sourceDerivation` retains the six source guards. `pair_path` establishes those guards from arbitrary sheaf families, two Sigma sections, an identity section between their first coordinates, and a section of the exact `SplitSheaf.propositionType` for the fiber. It evaluates the chosen derived source term as an identity between the supplied Sigma sections. The model uses `Type (max u v)` sections for site objects in `Type u` and arrows in universe `v`.

The same example contains `Examples.GuardedRuleInstantiation.stablePremise`, which supplies a stronger stable-theory premise to a retained weaker certificate, and `piContainingArgument`, which instantiates a retained certificate at an actual target Pi expression. These exercise the admission helper's two distinct boundaries without asking ordinary pair-path callers to manage certificates.

## Scope of the comparison

The raw expression variable type remains `Type`, as in the existing guarded source language. Semantic specializations must retain the actual interpreter's universe bounds. These source derivations add no resizing rule, host choice of a truncated inhabitant, or arbitrary-family sethood rule.

Generic finite-parameter instantiation is different from proving that substitution of a chosen whole source recipe equals a recipe independently rebuilt in a new context. The selected-term arbitrary/composite contextual equations remain separate obligations unless explicitly supplied by a consumer.

The finite-specific embedding-fiber proof, comparison with Cubical's `isEquiv(cong)` embedding contract, arbitrary-domain span normalization, the internal enumerable witness object and its small/large comparison, and the original `ProperlyFinite` implication remain under #746. The [actual sheaf decision comparison](sheaf-decision-comparison.md) supplies a separate semantic component. Lean validation of either component does not certify Myers-side Agda integration.
