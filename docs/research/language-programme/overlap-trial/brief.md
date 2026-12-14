# Which comparison edits should be authored as overlapping sets?

In [#931](https://github.com/VladimirMarko/conaled/issues/931) an author
wants to explain why two values are related and make both grouped and
isolated edits. Decide which authoring and evidence choices deserve
further use. Avoid requiring users to accept one model of comparison.
An experimental authoring option should earn its complexity. Syntax,
default and representation are open. Preserve existing matrix clients,
legal middle inputs, the two primitive checks and replay against the
author's input.

Base `718749a202b3e7e710bbcb61d7ade52fdea6b85b`, frozen local trial
`d0e6ac7b88a4c3a79ed66499559bbffb32486fe3`. Inspect the five changed files,
the [original comparison guide](../relations.md), Examples/RelationSource.lean,
Examples/TheoryRelations.lean, Examples/RelationReplay.lean and
scripts/Relations.lean. The project environment has Examples.OverlapSource
built. The trial uses nonempty intersection of two sets to express an
allowed pair. This gives one name to a whole rectangle. The general
lookup and representation lemmas build. The paths fixture expands to
the original rows and the positive route proof replays. These checks
do not choose a representation.

A `groups NAME LEFT RIGHT` line replaces a `relate` line. Follow the
three names with one word per left value, a separate `/` and one word
per right value. Each word is a colon-separated list of identifiers
or `-` for no memberships. Try these commands from the repository root
in the project shell, with output files under your assigned directory.

```bash
groups() { lake env lean --run scripts/Overlap.lean "$@"; }
g=experiments/theory-files/paths.groups
groups "$g" expand negative > "$out/path.relations"
groups "$g" emit "$out/path.relations" path negative 0 0 1 1 > "$out/Proof.lean"
lake env lean -EhasSorry "$out/Proof.lean"
groups "$g" diff "$out/edit.groups" negative
```

## Independent lenses

* Author experience. Invent a new small case. State the intended pairs
  before editing. Compare editing the same example as matrices and as
  groups. Make one edit affecting several pairs and another affecting
  exactly one pair. Try an error and its recovery. Compare actual input,
  changed cells, diagnostics and replay work. Save your inputs and
  attempts. Include enough detail in the report to reconstruct the case.
* Contract. Assess what replay guarantees for an operation and for a
  legal route. Probe a small adversarial example. Which claims about
  dimensions, labels or preservation are stronger than the evidence?
* Alternatives. Test a genuinely different presentation for a grouped
  change and an exception. Compare setup, recurring author work,
  checking, evidence gained or lost and failure modes.

These lenses separate editing, the mathematical contract and comparison
with different designs. Work independently in the assigned private
directory. Use existing builds only. Inspect the frozen sources,
record prior exposure, avoid other reports, and leave the checkout,
issue tracker and shared verifier unchanged. Keep runs bounded and
preserve useful failures. Write an initial `report.md` there. Give
a recommendation, strongest evidence for retention, risks, affected
clients, smallest discriminating next test and reproducible evidence.
Distinguish experiments from predictions. Use primary sources for
external claims. Write for readers without local scratch files.
