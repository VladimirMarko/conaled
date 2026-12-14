# Can an author extend the edit language?

Independent comparison under #988 in programme #900. Use the published
baseline at `414c2f899b238a3c910224db5aa8e1f6cad5ba9f`. The first question is whether a language with
ordinary functions and predicates gives the author control over an
unanticipated change using only the existing library. The second is
whether it saves work overall once proofs and checks are counted.
A failed attempt with a precise reason is useful. The comparison
makes no general claim about human productivity or core semantics.

Three initial perspectives are independent. A setter selects one
change unseen by the authors after the baseline freezes. One author
uses the expression reader, the other direct Lean. A subsequent
independent reviewer checks the intended task against both results.
The shared checkout is read-only. Each participant uses their own
private area. Do not read other submissions, attempt logs, reference
answers or the setter's directory. Do not exchange hints. Preserve
original reports before comparison. Record prior exposure and any
unexpected exposure. There is no assumption of model diversity.

## Decision and evidence

Vladimir wants authors to be able to invent languages, meanings
and evidence with a small general semantic core if feasible. He
values inspectable proof choices and execution. One candidate
represents programs as functions of the supplied operations.
A predicate over whole programs supports induction. A direct Lean
grammar offers a competing route with inductive types and tactics.

Read docs/research/language-programme/{workflow,document-rows,edit-language}.md
at the pinned commit. The original edit stores a temporary heading
and copies it into the body. Both routes have checked the same typed
term and all-input equation. A shared copy error passed the authored
simulation, then failed independent readback. Final rows can express
exchange and cannot recover attempted writes. The choice is open
when an author changes the language. Do not infer a global migration
from the trial.

The setter considers competing contracts, the expression author
tests what the library can express, and the direct author tests what
a different representation saves or costs. Inspect source evidence
independently. Leave each report as report.md in the assigned area.
Include the decisive example or counterexample and its location,
remaining uncertainty, and a realistic alternative with adoption or
migration costs. Distinguish checked work from proposals.

## Running a submission

The coordinator provides a private working directory with your
editable files and a copy of check. From the repository root, run
`lake env bash "$work/check" ROUTE "$work" practice` with your own
absolute path and route `forms` or `lean`. Use 1 through 8 in place
of practice during the change. Each invocation saves the files and
diagnostics in a new subdirectory named by the attempt. Keep these
copies unchanged. Do not add other files to a submission. Report
the selected attempt number. Keep reports readable without private
paths or session identifiers.

## What stays fixed

Both authors may inspect the published document example, both
implementations, their imports and the reader at the baseline.
The library, reader, compiler, validation rules and the unseen
tests are fixed during authoring. Use the project shell and ordinary
resource policy, with no admissions, options, native_decide, custom
elaborators or extra imports. The coordinator may address infrastructure
issues or clarify a requirement equally to both. No other help or
delegation. Save every attempted submission before checking it.

* In the direct route, the editable submission consists of
  `Edits.lean`, `Rows.lean` and `Stack.lean` from the direct example.
  Append new declarations in these files as needed. Keep the same
  imports. Use Lean declarations and ordinary proofs.
* In the expression route edit only `edit.forms`. The installed
  expression library and syntax stay fixed. Use forms for the new
  terms and proofs. In both routes the independent comparison,
  negative controls and realization theorem are external clients.

Both routes must keep the meanings of the original programs, the
direct action, intermediate rows with lookup, typed terms and real
stack execution with an arbitrary untouched tail. Preserve access
to the corresponding old definitions and theorems for old callers.
Extending a grammar can invalidate external inductions or an old
converse. Identify these costs even when outside the submission. Do
not assume such clients remain valid. No hardcoding for the chosen
input, weakening the quantifiers or adding a target primitive.

## Practice, then change

First submit the unchanged project through the assigned checker.
Record which definitions supply direct and row actions, why the
preservation argument holds and how to run the old example. The
coordinator checks the old example and proof on each submission.
If either fails to establish the baseline, stop before disclosure.
The author then receives only the common change request. Preserve
every submission separately. A setter must commit the full task and
an independent reference including controls before release.

Use up to eight submitted checks after practice, with up to 30
minutes of active authoring from receipt of the change. Report
interruptions and exclude coordinator delays. No extra private
compilation beyond these attempts. Stop earlier on success or a
specific obstruction with no promising repair. Keep the best result
and identify the first missing facility on failure. Independent
replay and review are outside the author budget. No implementation
feedback until both submissions are frozen.

## Evidence and decision

Record time in UTC at each stage, access to help, changes to
declarations and proof cases, reused proofs, rejected attempts and
any unchecked claims. Supply an individual report on which route
to prefer here, the strongest counterargument, confidence limits
and the smallest useful next test. The coordinator compares source
bytes and line changes, cold-process replay on prepared dependencies,
proof and lowering work, diagnostics, remaining trust and reviewer
work. Include costs outside the edited files. Missing measurements
must be identified. A passing process exit alone cannot establish
the requested meaning.

Require an independent check of the selected program, the new
meaning on every legal input, the preservation proof and the actual
stack result including the extra tail, plus a discriminating check
beyond the misleading example. Record any extra argument the
reviewer must supply. Prefer a route for this kind of change only
when all these obligations hold on the frozen support and repeated
work falls without losing the relevant evidence. If both pass and
costs disagree, keep the decision conditional. On failure isolate
whether the obstruction belongs to this attempt, the library,
the reader, the representation or the mathematical contract.
