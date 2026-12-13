# Formal development

For new and changed Lean code, follow
[Mathlib's naming conventions](https://mathlib.org/contribute/naming.html),
including acronym casing and embedded identifiers in theorem names.

When adding or changing Lean definitions and theorems, use
[example-driven development](../../.agents/skills/example-driven-development/SKILL.md)
to develop checked specializations and applications alongside the theory. For
every new or changed formal claim, perform its statement review to check that
the formalization expresses the intended mathematics. Reuse existing cases where
they suffice. Use [tdd](../../.agents/skills/tdd/SKILL.md) when executable behavior
needs runtime tests.

At the first dependent rewrite failure, transport normalization failure or
elaboration timeout, consult the
[dependent elaboration cases](../research/dependent-elaboration-cases.md) and
[resource policy](../language-direction.md#elaboration-resource-budgets).
Preserve the intended statement and assumptions when trying these repairs.

- If `rw` leaves an equality witness at the old type, try
  [explicit substitution](../research/dependent-elaboration-cases.md#checking-a-substitution-suggestion-868)
  with `subst e` when the equality identifies a variable.
- If transported isomorphisms have different endpoints,
  [eliminate the endpoint equalities](../research/dependent-elaboration-cases.md#evaluating-transport-847)
  before comparing their components.
- If direct application times out at `isDefEq`,
  [specialize the proof](../research/dependent-elaboration-cases.md#triangle-conversion-848)
  with an inferred `have w := …`, then use `exact w`.
- If rewriting stalls after unfolding a composite,
  [keep its components named](../research/dependent-elaboration-cases.md#where-the-shift-stalls-867)
  to limit what the rewrite must match.

Retain materially new cases and repairs in the casebook and reconcile unresolved
follow-ups with the standing tracker [#834](https://github.com/VladimirMarko/conaled/issues/834).

Formal changes require the applicable build and proof audit using the acceptance
modes in the [build and audit guide](../development.md#build-and-audit).

Before using the standalone orbifold formalization as a source, proof reference,
or implementation example, read its
[source guide](../history/orbifold/standalone-formalization/README.md).
