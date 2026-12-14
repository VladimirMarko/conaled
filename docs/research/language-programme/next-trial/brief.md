# What can an author compose without extending the host?

Decision for [#900](https://github.com/VladimirMarko/conaled/issues/900).
The user wants a language in which authors can invent languages,
models, interpretations and preservation arguments. Keep open whether
a minimal semantic core needs to recognize any of these concepts.
Several languages are possible. Preserve inspectable elaboration and
evidence, distinguish semantic requirements from ignorable optimization
hints, and exploit the categorical compiler where it helps. Compilation
to Lean is an eventual goal with low scheduling priority.

## Proposal to test

Build a runnable author language over the existing finite first-order
experiments. Let the author name several theories, programs, models and
interpretations independently in one document, name paths including
identity and composition, and apply those paths to programs or use them
to pull models back. Allow branching reuse of the same component rather
than fixing a source, middle and target per job. Compare two paths on a
chosen observation with replayable evidence. Begin with the existing
finite arities, table models and terms. Try to elaborate declarations to
ordinary library definitions, keeping their particular operations out
of the trusted core. The motivation is to make changing one model or
one route possible without rebuilding the other declarations by hand.

This proposal is a candidate next experiment. The operations, scope,
substrate and order of work can change. It is not a commitment to a
graph syntax, a semantic universe, a particular proof theory, an
implementation language or a single general format. A useful verdict
can reject the proposal or recommend a more revealing experiment.

## Baseline

Use only published commit 779a4a10864c66040336371f5fdce1914346f494
with git show, git grep and related read-only commands. No uncommitted
inputs. See docs/research/language-resources.md and the index under
docs/research/language-programme. Inspect relevant implementations
and actual authors' files. Examples/InterpretationFile.lean has a
two-map job. Examples/ScriptReplay.lean and experiments/interpretations
contain proof and model cases. The dependent branch results distinguish
semantic expansion from proof reflection. Packet, held-out weaving and
other language experiments are available as controls. Existing clients,
their observations and independent proof audit remain available.
The new trial need not migrate any of them.

## Three independent questions

* Contract. Which claims can the existing constructions actually
  establish? Test the boundaries between execution, a chosen model,
  preservation of derivations and equality of interpretations. What
  minimal additional obligation would change the answer?
* Author. Attempt one concrete change using the published files and
  code as a paper exercise. Locate the largest real burden on authors.
  Would the proposal remove it or relocate it? Suggest a discriminating
  task with observable outcomes and a serious alternative control.
* Alternative. Compare a genuinely different next move against the same
  goal, including one use outside the current finite mathematical
  setting. What would expose accidental specialization early? Identify
  the cost and risk of your alternative as well as the proposal.

Write a short self-contained Markdown assessment for the assigned
perspective in its own private directory as report.md. Record concrete
source locations, recommendation, strongest case for retention, risks,
smallest useful alternative, discriminating test and validation limits.
Keep the investigation read-only except for that report. No builds,
external research, tracker changes, cross-reading or further agents.
