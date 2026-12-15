# Retaining named program uses

The question in #1049 of #900 is how to read and check a short sequence
of named scoped programs without unfolding an exponentially large tree.
Preserve individual occurrences, their resolved definitions, scope and
the selected action and proof. Author abstractions should be inspectable.
Equal results need not license reuse across different inputs or edits.
A new core language feature is optional. Keep the ordinary route usable.

Pin 980efb02c25c493a8f0b08948dab8022a85e164e, especially
experiments/expressions/{family,law,sharing,correspondence}, the
language-programme reports on sharing and source checking and
scripts/forms.py. No current worktree changes enter the assessment.
In law/author.forms replace example by an alias and a distinct twin
both naming xref, row0 concatenating those names, then row1 through
rowN each concatenating the preceding name twice. Define inner at
depth one as cat of here and outer alias. Define reuse at depth two as
cat of here and outer inner. Use local rowN (local inner reuse) with
the appropriate explicit contexts. Compare small N with 64. Never expand
the latter. The ordinary program reader follows aliases recursively with
a depth guard. An edited reference can have a definitionally equal body.

One proposal would reuse the byte and declaration checks and read
reachable definitions once in dependency order. Each typed row records
the required depth and retains every resolved edge. Emit named Tree
definitions in Lean with a compositional equality to the author's
program for each row. Check the resulting selections independently.
Use the existing law installation for the action and a cheap consumer
on the large input. Measure reading, handoff, elaboration and execution
separately. Decide whether this suffices or a different representation
or verification boundary is necessary. A graph of definitions alone
does not specify how to cache results under binders.

## Independent perspectives

* Semantics assesses scope, agreement with the previous reader, selected
  declaration and proof identity and counterexamples under edits.
* Costs assesses where sharing is lost and the cheapest convincing
  experiments, including elaboration, kernel checking and large runs.
* Alternatives compares representations and trust boundaries, including
  mechanisms beyond current local practice. Which obligations disappear
  or move and which existing clients matter?

Read the pinned evidence, using only read-only inspection. No builds,
tracker changes, delegation or contact with other sessions. Keep drafts
independent. Use the design-challenge report criteria. Save a concise,
self-contained initial assessment for publication in semantics.md,
costs.md or alternatives.md respectively beside this brief. State prior
involvement or exposure. Distinguish checked evidence and proposals.
