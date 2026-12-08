# Frozen author interface

Import `SquareKit.ObservationFrontend`. Write:

```lean
observation answer : Nat → Nat :=
  fun n => (n + 1, noncomputableMathematics n).1
```

The declaration body is ordinary Lean syntax. `answer` is executable;
`answer.source` retains the original mathematical expression;
`answer.correct : answer = answer.source` is generated and kernel-checked.
Write parameters as lambdas. Use ordinary `def` or `noncomputable def` for
shared producers and named combinators, including those in other modules.

Supported cases are pure total pair/record projections, nested projections,
lets, named transparent nonrecursive composition, returned lambdas and captures,
and dependent records whose requested runtime data does not demand the index.
Certified composition uses the existing `Squares.compose` and `Squares.vertical`.
Their mathematical commutation obligations are unchanged.

An opaque or irreducible producer needs a public observation equation.
The provider can register a proved equation with `@[observation_rule]`.
Equations are kernel-checked, including equality of the complete requested
result. The attribute uses Lean's simplifier matching; it is not an
arbitrary semantic-equivalence solver. `Examples.ObservationFrontend.Providers`
contains reusable provider examples and the exact stable-sort/head certificate.
It is setup evidence, not required caller boilerplate.

Remaining unavailable runtime dependencies produce a missing-capability
diagnostic. IO and declared partial recursion produce unsupported-setting
diagnostics. Effects, exceptions and divergence are not discarded under a
strict operational contract. Normalization and elaboration have finite budgets.
The frontend does not infer new algorithms or recover information omitted from
a runtime representation.

## Independent trial protocol

Root supplies fresh held-out tasks and authors after freezing this interface.
The implementer has not supplied their tasks or solutions. Record:

- frozen snapshot, task text, model/configuration and available documentation;
- each attempted source and exact check command/result;
- annotations, mathematical proofs and extraction-specific work separately;
- assistance and interface changes, including failures;
- a matched direct/staged baseline under the same full mathematical contract.

The existing implementer examples test functionality. They do not count as
independent author evidence.
