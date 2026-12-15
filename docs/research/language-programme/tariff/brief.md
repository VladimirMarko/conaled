# Sharing a scoped handler

Which work should be retained and how can a compiler decide before
paying to build every candidate? #1048 under #900 asks for inspectable
choices with different costs, preserving the ordinary compilation route.
The author should still be able to introduce handlers by mathematics.
Keep the core small. No particular cost model or policy is mandated.

Inspect bfb3ffb051f27e2db0983de9bfaa7a75abc14236 only, especially
docs/research/language-programme/sharing/README.md,
experiments/expressions/{sharing/Ordinary,law/Recovered}.lean,
experiments/expressions/law/author.forms, Applications/Stack/{Retain,
AssemblyCost}.lean and the issue. All proposed trials here are total
straight-line programs, without effects or branching.

A candidate applies the author's naturality law at the open code
interpretation, relates the term to the recovered recipe there, then
compares policies for a repeated fork. One can bind the seed, bind
the body result, select a direct stack dup or drop a dead argument.
An analytical pass could price several policies using one traversal
of the body. A mixed use of body and seed and deeper references should
test the policy. An alternative is a different target representation
that changes what needs to be decided at all. These are hypotheses.

* Contract asks what equality and preservation the existing law
  actually buys and where a further proof is necessary. Include
  a source and proof selection test.
* Cost asks for a defensible accounting of discovery and retention.
  Challenge the tariffs, storage, control cases and claimed comparisons.
* Alternatives looks beyond the existing compiler for a different
  route, where advantages depend on the model and which small
  discriminator to run.

These lenses separate soundness, cost and missed alternatives.
Read-only inspection, no builds, tracker actions, implementation edits,
delegation or contact with other assessors. Save one independent report
beside this brief as contract.md, cost.md or alternatives.md according
to lens. Do not inspect peer drafts. Use the design challenge criteria,
include concrete evidence, prior exposure, assumptions and limits.
