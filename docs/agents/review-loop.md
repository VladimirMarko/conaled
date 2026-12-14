# Review-and-fix procedure

Read this before coordinating a ticket, integration, or whole-task review loop.
The calling workflow assigns a reviewer and an implementer, supplies the spec
and standards pointers, and chooses the review base. Reading this procedure
does not create another agent layer. The reviewer coordinates corrections;
the implementer implements an assigned iteration and returns, without
recursively launching the enclosing workflow. `code-review` retains its
independent Standards and Spec subagents.

## Review scope and handoff

Group changes around a claim and the client observations needed to establish
it. Check increments locally and keep early statement review for risky claims.
Review a constructor, its preservation proof and a dependent client together
when any one could hide a weaker guarantee. Split independently deliverable
work or a scope too large to inspect, recording dependencies and the final
integration check. Keep the original acceptance obligations across splits.

For initial dispatch use fresh context when supported. Record unavoidable
prior exposure. Give the coordinator and both axes a short index linking to
the full versioned request and amendments, scope and exclusions, base and
candidate SHAs, diff command, applicable standards, validation evidence and
limitations, and persistent findings. Make original evidence accessible for
independent inspection. Omit implementation conversation history unless it
contains necessary requirements or evidence. Reuse the same reviewers on
corrections where available.

## Candidate and record

The [task authority guide](task-authority.md#workflow-selection) distinguishes
internal snapshots from deliverable commits. Ordinary local or no-commit work
uses this procedure without another permission request. If an explicit Git-object
restriction prevents the required capture, report that specific blocked step and
preserve permitted local work. Do not bypass the restriction, substitute an
unapproved review method, or repeatedly ask for publication permission.

Pin each round to immutable base and candidate commit SHAs and record the spec
version or saved contents used for acceptance. Check that the diff from a
supplied baseline includes all task changes and excludes unrelated edits.
Keep the base stable across ordinary fixes so each round covers the whole task change. For a ticket that
incorporates a newer integration tip, use that exact incorporated integration
commit as the next round's base, verifying it is an ancestor of the candidate.
This excludes other tickets' integrated changes while including the ticket's
remaining changes and its conflict resolutions. Record the base change and
carry all findings forward; a finding disappearing from the diff is not a
resolution. The full-spec integration review retains its original starting
base. Review snapshot files, not a concurrently edited checkout.

Use `scripts/review_snapshot.py` for Git capture and comparison. Before editing,
run `baseline` with explicit task scope; for an existing committed baseline,
use `validate`. Before each review, run `candidate` for current-checkout work
or `validate` for an existing committed candidate. Save the complete JSON
receipt outside the checkout and give it to the reviewer with the full
requirements. See the [CLI reference](review-snapshot.md) for manifests,
mixed ownership in one file, and ticket/integration modes. A failed command or
incomplete JSON output supplies no candidate evidence.

Pause writers during capture. The helper preserves the real index, HEAD,
branch and working files, constructs through a temporary index, and retains
immutable commits under helper-owned refs. It does not establish ownership or
prevent other processes editing the checkout. Scope and same-file projections
remain the caller's responsibility. Inspect the returned diff command and
inclusions/exclusions before releasing the stable capture window. Synthetic
candidates descend from the captured base; sibling snapshots parented only to
the original HEAD would incorrectly include pre-existing unrelated changes.

Maintain one review record outside the source diff, accessible to the reviewer
and implementer. Record each round's SHAs, spec version, validation results,
and findings in separate Standards and Spec sections. Give findings stable
identifiers and retain their status across rounds: unresolved, fixed with
review evidence, or explicitly resolved with a documented reason. A fresh
review does not erase prior findings.

## Reuse across review entry points

Use one ordinary review loop and finding record for a task's acceptance scope.
`implement`, direct `code-review`, and optional `originator-review` may refer to
that same loop; invoking another entry point does not require another review
of an unchanged candidate. Reuse completed Standards and Spec outcomes only
when base, candidate, requirements, applicable standards, and validation inputs
match. Record that reuse rather than dispatching the same reviews again.

The coordinator reconciles findings and evidence; it does not perform a third
Standards or Spec review. Originator review assesses retained intent directly
in the originating session. When requested during implementation, collect its
findings with ordinary findings before preparing the next candidate where
practical. Its corrections go through the existing implementer and reviewer;
reuse them while available, or hand their record to replacements.

A changed candidate still requires both ordinary axes to review the full task
scope. Retain prior analysis and matching validation evidence so reviewers can
focus on changed content, affected dependencies, and unresolved findings without
repeating unchanged exploration. A no-change originator assessment does not
invalidate ordinary approval. Originator review cannot replace either ordinary
axis, and ordinary review cannot claim the originator's retained intent.

## Validation of the candidate

Validate the captured candidate in an isolated checkout using the repository's
[development environment](../../README.md#development-environment) and
[required checks](../../README.md#build-and-audit). Earlier results may be reused
only with evidence that the validated source tree, dependencies, configuration,
and other relevant inputs match this candidate. Record the commands, results,
input identity, and coverage in the review record.

For integrated Lean changes follow [candidate verification](../candidate-verification.md)
on the captured SHA. Preserve the resolved commit and `.lake/verification.json`.
Immediately before acceptance verify the receipt against that approved SHA.
A failed or mismatched record check requires investigation and applicable
revalidation. The record covers the build/axiom audit only; retain evidence for
other required tests and both review axes. Before/after input checks do not
replace checkout isolation or prove absence of transient edits and undeclared
external inputs.

A live-checkout check may depend on unrelated edits excluded from the review
snapshot. When those inputs differ or their identity is uncertain, run the
applicable checks against the captured candidate. Missing or failed required
validation prevents passing; report limitations explicitly. Apply this rule to
every correction candidate. Immediately before acceptance or merge, run the
helper's `compare` against the accepted commit or paused live checkout with the
approved receipt and explicit exclusions. A mismatch requires another review
round. Retain its output alongside the independent review and validation
records. This content comparison does not certify execution of validation or
its external inputs.

## Repeat until passing

1. Run `code-review` with the pinned base, candidate, spec, and existing finding
   record. Both axes review the full candidate, including prior corrections.
2. Reconcile the reports with the record. The reviewer verifies proposed fixes
   and any reason offered to resolve a finding without a change. Keep disputed
   findings unresolved until the requirement or disposition is established.
3. Send unresolved findings to the implementer with their identifiers. The
   implementer returns corrections and relevant validation evidence. Capture
   the resulting candidate and repeat review, including for improvements made
   independently of the findings.
4. Pass only when both axes have no unresolved findings on the same candidate.
   Return the base and candidate SHAs and both reports with the finding record.
   Before merging or declaring completion, the caller verifies that the result
   being accepted matches that candidate. Later edits, integration conflict
   resolutions, or other changes require a new round; an older approval does
   not approve a newer tip.

If a dependency, missing decision, or repeated lack of progress prevents
resolution, return the latest candidate, unresolved findings, attempted fixes,
and the specific blocker to the caller. Leave completion pending; do not turn
an iteration limit or an unavailable reviewer into approval.
