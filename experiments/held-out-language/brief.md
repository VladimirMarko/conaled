# Can an author define the extension and its interpretations?

The [trial](https://github.com/VladimirMarko/conaled/issues/871) asks
whether the experimental facilities help an author extend an unfamiliar
dependent language. Can users supply a meaning of language, interpretation
and preservation that the checker need not anticipate? Keep both the
contract and the evidence inspectable. The decision concerns expressiveness
and author cost. No optimization or core primitive is assumed.

## Available before choosing the extension

Use the repository at 06b9e5a77744e060b62ce7291767a5477e8460bb with its pinned Lean 4.35.0 environment.
The following facilities, and the rest of that revision, are frozen.

* The first-order language and dependent finite displays in
  SquareKit/FirstOrderDisplay.lean support maps, pairing, lifting,
  substitution and observation. Their carrier and formation grammar
  are restricted. See docs/research/language-programme/guarded-choices.md.
* The user-definable recipe language in experiments/recovery-search/Discovery.lean
  supports finite selection and residual goals. It does not certify
  its own printed expression. See docs/research/language-programme/inference.md.
  Use a separate Lean invocation for the expanded proof. Ordinary direct
  terms and user-written proof functions are also available.
* You may read repository examples, use the existing public library
  and define local syntax, models, laws, rules or clients in ordinary
  Lean. Keep explicit which work uses the experimental language and
  which work is still supplied by the host. If the frozen facilities
  cannot express a requirement, retain the failed input and diagnostic
  before trying a local alternative. Do not revise a shared facility.

## Procedure and assistance

One fresh author chooses the domain, dependent language and unforeseen
extension after this freeze. Before coding, deposit the immutable
intent separately. State the source judgments, computation, expected
observations, order-sensitive change and discriminating client without
prescribing a representation or proof. Choose outside the repository's
development examples, including the previous packet, queue, zipper,
setting and cubical trials. Explain novelty and any previous exposure.
Check for related work in the project before committing to the choice.

Three independent perspectives use that same intent. The extension
author tests the available assistance and its limits. A direct author
tests the cheapest ordinary implementation. A third author challenges
the contract and looks for a counterexample or weaker adequate
alternative. The two further authors see the frozen intent only, after
its deposit. Do not inspect the other trials or share conclusions.
No coaching on how to solve the task. Use the supplied local development
environment and existing repository documentation. No further agents,
external services, library edits, shared build changes, budget changes,
admissions or tracker operations. Preserve failed probes locally.

Check identity, noncommuting repeated substitution, the new constructor
under a binder, both interpretations, preservation, composition with
a further comparison and the downstream client's actual witness. Test
what survives when information or a hypothesis is missing. Distinguish
manually supplied mathematics, argument inference and proof synthesis.
Record setup, repeated use, changes, assistance, failures, fixes, checking
and limits. Keep evidence of at least one editable independent replay
with discovery disabled in the assisted trial. Any proposal to add a
primitive must identify what cannot be done with the frozen facilities.

Preserve a short report per perspective with evidence, the strongest
reason for retaining the design, a limitation, recommendation and next
test. Use repository-relative paths. State any available model, effort
or resource information and unavailable fields without runtime probing.
The coordinator will compare the initial reports and prototypes, replay
them independently, record unresolved differences and seek separate
acceptance review. No generality or productivity inference from one trial.
