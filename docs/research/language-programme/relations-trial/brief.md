# Are explicit comparison matrices useful to language authors?

For [#928](https://github.com/VladimirMarko/conaled/issues/928) assess
whether to keep this representation of finite comparisons and what to
change next. Users should be free to invent meanings and preservation
without requiring a new compiler primitive for each example. Keep
evidence inspectable and the eventual core open. This bounded first
iteration need only work for a one-sorted finite vocabulary. Surface
syntax, representation and adoption remain open.

Base `a338ba5153931279da667bff6d439fdaa7807f1b`. Frozen uncommitted trial `2eacccae66a6988bf46b106c980615235dcc7e36`.
See `docs/research/language-programme/relations.md`,
`experiments/theory-files/paths.relations`, `scripts/Relations.lean`,
`Examples/{FiniteTheory,TheoryRelations,RelationSource,RelationReplay}.lean`.
Compare the shared labels in `docs/research/language-programme/theory-files.md`.
The existing example executes, with separate positive, refutation,
missing and blocked proofs checked. A matrix admits arbitrary pairs
while keeping finite search possible. The candidate uses two direct
edges at most and separately checks model limits. Preserve authored
relations and distinguish an open-term claim from a specific legal
run and from universal input transport.

## Three independent questions

* Author. Invent a different application and change its comparison
  without changing Lean or the reader. Before writing the file, record
  intended meanings, expected results, and a distinguishing failure in
  `intent.md`. Use different carrier sizes, a many-to-many relation,
  composition and a direct control. Save `author.relations` and try the
  replay. Record attempts and effort. A failed experiment is useful.
* Contract. Investigate what the composition and domain evidence
  actually imply, and whether the interface loses or assumes something
  important. Try the strongest small adversarial control you find.
* Alternative. Compare a genuinely different authoring or evidence
  mechanism for the same capability. Test a small discriminating case
  in isolation. Include setup, recurring work and evidence lost or gained.

Use the project shell and already built modules. Restrict experiments
to your assigned private directory, saving your initial `report.md`
and any scratch files there. No source edits, shared builds, tracker
changes, publication, exposure to other reports or coordination. Limit
individual runs to reasonable resources. Retain failed attempts.

Report your recommendation, strongest evidence for retention, concerns
and consequences, smallest useful correction and remaining tests.
Separate verified claims, risks and unknowns. Supply reproducible
examples or commands with source locations. Cite primary sources with
hypotheses for external claims. Record prior exposure and limitations.
Write for readers without local scratch files. Individual trials do
not establish general productivity or model diversity.
