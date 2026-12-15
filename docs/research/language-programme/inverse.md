# When an operation is determined but cannot be implemented

Suppose an author can use inversion, multiplication and the identity.
The target implements only multiplication and the identity. The author
promises the group laws. Every valid inverse on a fixed monoid agrees
with every other one. Can a compiler always eliminate the inverse?

**No.** A class of groups admits a single first-order expression for
inversion exactly when there is a positive integer m such that every
element of every group in the class satisfies xᵐ = 1. The bound is
part of the mathematical contract. Knowing only that each group is
finite leaves it unavailable.

## What a compiler can use

[`criterion`](../../../Examples/MissingInverse.lean) gives both directions
for one input and one output of base type. Terms can use arbitrary
intermediate products, unit, projections and shared bindings.

* Given m = k + 1, choose `candidate k`, which computes xᵏ. Multiplying
  by x gives the identity, so this is the inverse. For a particular
  finite group with N elements, `for_table` supplies N! as a sufficient
  exponent. The existing [finite power theorem](../../../SquareKit/FiniteMonoidPower.lean)
  gives an idempotent, and the only idempotent in a group is the identity.
  The term has k multiplications. This coarse bound is useful for
  existence and can be impractical for code generation.
* Conversely interpret each occurrence of the input as one, the
  identity as zero and multiplication as addition. This counts even
  occurrences reached through a shared variable. For any monoid and
  any x, raising x to this count gives exactly the term's value,
  by preservation along n ↦ xⁿ. Thus a term with count k that computes
  inversion forces x^(k+1) = 1 throughout the class.
* For every proposed term, take the cyclic group of order k + 2.
  On the generator, exponent k + 1 still falls short of the first
  positive return to the identity. `no_finite_term` uses this particular
  finite group to refute the term. This also rules out a term correct
  on all groups.

The conclusion concerns this syntax. A target with equality, iteration,
a table size argument or its own inverse primitive has other options.

## Missing operations and admissible models

The [unrestricted test](partial.md) still rejects the inverse. It also
rejects the expression that multiplies the inverse on the left of the
input. That second expression has the constant implementation 1 on every
valid expansion, as `recover_unit` checks. The two-value test remains
exact for its original contract covering *all* interpretations.

An expansion of a monoid amounts to supplying a function
satisfying both inverse equations. `determined` uses associativity and
the two units to show any two such functions agree. Some models admit
none. Capped addition on zero and one has an absorbing one, so one
cannot have an additive inverse. Even preservation by all monoid
homomorphisms between expandable models is insufficient here.

## A sufficient test for a general typed signature

Fix equations on the retained operations. For each small model M
of those equations, supply a type X(M) describing its possible
expansions. This can be empty. A request specifies an operation on
each expanded model with the same input and output types everywhere.

[`on_expansions`](../../../SquareKit/FirstOrderRelative.lean) assumes
that the free model on the typed input admits an expansion. Then
representability by a single term over the retained signature is
equivalent to preservation by every homomorphism of the retained
signature between expanded models. The homomorphism need not preserve
the supplied extra data. In particular, taking the identity between
two expansions of the same model forces agreement on that model.

Take any expansion at the free model and apply the request to the
generic input. `Stable.specialize` shows how evaluation in any other
expanded model transports that result to the requested answer. As in
[relative recovery](relative/README.md), one can pick representatives
for the finitely many result components within a proof of existence.
This does not supply an algorithm for finding an expansion or selecting
the representatives. The old theorem takes X(M) to be unit everywhere.

[The inverse example](../../../Examples/InverseExpansion.lean) encodes
the three monoid equations and the two extra equations. `stable`
proves preservation by using the uniqueness of an inverse. If the free
monoid on one generator admitted an expansion, the general theorem
would give a single term working in particular on all finite groups.
`no_free_expansion` derives the contradiction. A specific request such
as cancellation can still be implemented even when this hypothesis
fails.

## Replay

Run `bash experiments/expressions/inverse/replay.sh` in the project
shell. It includes the unrestricted author trial and keeps its literal
route. The [scoped client](../../../experiments/expressions/inverse/Scoped.lean)
uses the author's unary tag recipe, now with inversion as the intended
tag and multiplication as the binary operation. This is a new provider
for that recipe. The word provider retains its original meaning.

The client substitutes the selected power expression at each unary call.
`installed` covers every author term, arbitrary saved stack and any
group satisfying the supplied common exponent law. In the nested
capture example it returns y⁻¹ x⁻¹ and the untouched stack. For the
cyclic group of order three, squaring works. Using the expression for
exponent two would just return its argument. The law fails and the
compiled control on inputs one and zero gives a different answer.
These cyclic controls are commutative. The general theorem fixes the
factor order without requiring commutativity.
