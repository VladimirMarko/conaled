# How much proof work can a library or elaborator save?

[Issue #1028](https://github.com/VladimirMarko/conaled/issues/1028)
and the #1027 comment are saved in the task record. Use commit
d376044359b9625165d786a0b33add9229dc9add. Ignore uncommitted telescope
work. Vladimir wants open-ended mathematical expressiveness, inspectable
derivations, a small general semantics and a useful language soon.

Consider a four-way comparison on the same statements. Vary ordinary
explicit induction versus the universal property of a free object,
and explicit arguments versus optional assistance. Keep the explicit
proof available. A candidate is a library adapter for equality on
generators and a way to omit repeated endpoints or parameters while
retaining named proof choices. Expansion into ordinary explicit
expressions and Lean checking may suffice. Other designs are open.
How should the trial expose false economies and unintended choices?

Inspect scripts/forms.py, Examples/FreeAlgebraLibrary.lean,
experiments/expressions/semigroups/{laws,clients,variation}.forms,
the direct Lean comparison and finite/finite.forms, and the
semigroups, finite, correspondence and materialize reports in
docs/research/language-programme. Keep the original ability to define
different predicates and laws. Do not move the completed client proof
into a host adapter. Preserve hypotheses and distinguish a sound
elaboration from the author's intended use.

* Mathematics. Compare the proof obligations and actual author work
  of free-object extensionality with induction. Identify the smallest
  reusable law, honest costs and a boundary for its reuse.
* Elaboration. Investigate feasible, transparent reconstruction and
  its relation to semantic correspondence. Find a discriminating
  ambiguity or type-correct change. Consider scope and binding.
* Evaluation. Challenge the baseline and propose a falsifiable cost
  comparison including setup, changes after freezing, diagnostics and
  an unrelated client. Do not author a held-out solution.

Each assessment is independent. Read applicable guides, inspect the
files and use small private probes if helpful. No shared builds,
tracked changes, tracker edits or access to other assessments. Keep
the report short and publishable. State prior exposure, strongest
case for retention, concrete risk, alternative, test, evidence and
limits. Separate observations from conjectures. Cite primary sources
for any external claims.
