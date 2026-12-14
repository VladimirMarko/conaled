# What can a second reader certify?

Consider [#1021](https://github.com/VladimirMarko/conaled/issues/1021)
at efa7e300d9fd1617ae8176b468be515b1a5d2fc2, a clean baseline.
Vladimir wants reusable mathematical library abstractions, ordinary
compilation without optional editor or optimization, checkable evidence
and a minimal general semantics. Core design and syntax stay open.
The question is what independent account of an actual authored file
suffices for meaningful acceptance. Read the complete issue in the
adjacent private issue file. Study scripts/forms.py, both words.forms
and challenge/after.forms under experiments/expressions/scope,
docs/research/language-programme/scopes.md, Examples/GraphTranslationValidation.lean
and relevant dependencies. Redirecting both program and answer passes
all generated proofs. An independent tree can expose this fault.

Consider a second parser of the author file and a structural relation
between resolved expressions and actual checked declarations, with
explicit imports, ordered declarations, binder indices and named proofs.
Compare checked translation or regeneration with independent validation.
What evidence would actually connect this to execution? Which changes
of spelling, proof, definition or environment must be visible? The
candidate is a hypothesis. Preserve the two clients and name a useful
checked subset where necessary. Keep ordinary compilation usable.

Three independent perspectives challenge different risks.

* Contract examines mathematical sufficiency, derivable laws and
  counterexamples to acceptance. Distinguish syntax and interpretation.
* Practice examines actual elaborated expressions, binder and reference
  behavior, coverage, interface costs and the smallest runnable tests.
* Alternatives compares architectures and finds hidden assumptions,
  reusable internal resources and ways to reduce the trusted boundary.

Use independent source inspection or small isolated probes with prebuilt
imports. No edits to shared inputs, no shared rebuilds, no tracker work.
Use only your named private scratch directory and write your own report
beside this brief. Do not consult the other assessments or coordinate
before the initial reports are fixed. Report recommendations, strongest
case for retention, concrete concerns with locations, smallest useful
correction and test, prior exposure and validation limits. Distinguish
executed checks, proposals and conjectures. Cite primary sources for
external technical claims. Keep reports suitable for publication.
