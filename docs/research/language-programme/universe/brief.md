# Universe choices on references

Which parts of a level assignment should be authored, inferred, and checked
against the installed code? Users want to define mathematical structures
and interpretations themselves, with a small core and inspectable
automation. For #1077 test a bounded capability before proposing a
language feature. Leave the original compiler and monomorphic route
available. Preserve reference identity, binder ownership and splitBit.

Inspect 490749c21fe1006f0c09dde3e8e3f35b1f7ee534 only, especially
experiments/expressions/rules/{levels,large}.forms, Examples/ExpressionLibrary.lean,
experiments/expressions/correspondence/{Source,Reader}.lean, scripts/forms.py,
SquareKit/Internal/CoreSyntax.lean and docs/research/language-programme/rules.md.
The same empty elimination has two accepted uses. The independent source
resolver currently fixes levels by global name. See issue for requirements.

One candidate is a separate list of choices by declaration, type or body,
and path to a polymorphic occurrence. Apply the list to already resolved
syntax, check coverage and arity, then inspect actual declarations. Test
monomorphic adapters and an independent reconstruction from explicit
argument types. A list could preserve the author's existing input but
might make editing fragile. Nothing requires this representation.

* Contract examines what substitution and observation laws establish.
  Identify controls for independently wrong assignments, including two
  levels or a level expression.
* Author examines how clients express choices and which edits reveal
  hidden costs or a misleading diagnostic. Compare the three routes.
* Alternatives tests whether a different division of responsibility
  could simplify the language or give stronger evidence. Consider
  approaches beyond the existing prototype and one discriminating trial.

The lenses separate mathematical fidelity, author effort and architectural
cost. Read-only local inspection, no builds, implementation edits, tracker
actions, other drafts, delegation or coordination. Write your concise
independent assessment beside this brief as contract.md, author.md or
alternatives.md. Follow the design challenge report criteria. Include
assumptions, primary evidence, exposure and validation limits.
