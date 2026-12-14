# Moving beyond fixed programs

Read [#1025](https://github.com/VladimirMarko/conaled/issues/1025).
The full request is also available in the private issue record.
Vladimir wants ordinary authors to be able to define their own meanings,
with a general semantics, transparent assistance, checkable results,
and an ordinary route independent of editor or repair services.
The question here is how far a small library can extend the checked
execution result of #1021 without recognizing every program by template.

Use experiments/expressions/{scope,correspondence}, the associated
docs/research/language-programme/{scopes,correspondence}.md, the new
semigroups experiment and Examples/{ScopeLibrary,BindingLibrary}.lean.
#1021 resolves the whole file into expressions but chooses a fixed
meaning for two program and action patterns. It checks actual lowering
and execution on each module by reduction. The erased name of a host
binder and selecting a different object-language slot have different
observations. Both uses of a local in the revised project depend on
the same outer scope. #1022 uses elimination via substitution for a
different algebraic question. Keep explicit source selections, the
actual checked public names, the independent semantics and arbitrary
inputs and tails. Runtime capture can stay a stated host boundary.
#1024 owns replaying that evaluation in the kernel.

Consider interpreting a restricted algebra of constructor definitions
and local actions from resolved terms, with a checked compiler to open
code and an equality to the actual installed lowering. What should be
fixed, discovered, proved or supplied by the caller? Compare alternatives
including an author-supplied presentation and direct indexed syntax.
Consider a genuinely new program after a freeze, a semantically relevant
change hidden by a test, harmless spelling changes and a second consumer.
Do not choose a particular held-out program for the final trial.

* Semantics lens. Which induction, equality and source coverage really
  connect the two languages? Identify a counterexample to a tempting
  shortcut where possible.
* Feasibility lens. Trace the real constructors, expressions and proofs.
  What could a user actually do? Identify the first difficult conversion,
  smallest credible change and discriminating test.
* Alternatives lens. Which formulation best supports more interpretations
  without making every user maintain a second implementation? Compare
  typed and untyped options, library and metaprogram boundaries, and
  recovery or information loss.

Each investigator works separately with the same brief and reports prior
exposure. Inspect actual sources, use independent reasoning or small
private probes with built imports. Do not read other assessments, change
shared files, manage issues or run heavy builds. Return a standalone
report suitable for publication, with recommendation, strongest case
for retention, concrete concerns, evidence and locations, minimal
correction or alternative, tests and limitations. Cite primary sources
for external technical claims. Separate executed checks from proposals.

Pinned sources are the pending #1022 candidate a761f7d3ec410f1a1fe1c4effe6f96cf38379cdc on cefdd7f5. Review of that change is independent.
