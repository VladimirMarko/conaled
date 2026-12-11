---
name: implement
description: "Use for implementation tasks from a conversation or written spec, including code, documentation, tooling, and skills. Work in the current checkout with independent review and fixes; planning and read-only investigation do not start this workflow."
---

Use `implement` for a whole task that fits one implementation-and-review loop.
Work in the current checkout and branch by default. The main agent implements;
a reviewer subagent coordinates review and requests corrections from it.
When an enclosing workflow already assigns implementation or review work,
complete that assignment within its existing loop instead of launching another.
Use an isolated worktree when requested or when concurrent writers make the
current checkout unsuitable. Establish the task's starting state in that
worktree, preserving any existing task changes that must be included. Snapshot
capture does not prevent editing collisions; leave other agents' files, index,
and branches alone.

This workflow requires no ticket decomposition. For exploratory work, preserve
the agreed outcome while revising proof strategies and task boundaries from
checked results. Record discoveries that change the plan and reassess affected
dependencies before continuing. A failed proof attempt does not justify
weakening the intended claim. Seek a user decision when the required outcome
or scope must change, rather than for routine replanning within it.

When repeated attempts leave the same obligation unresolved, experiments copy
substantial shared setup, or an interruption leaves check status uncertain,
use [iteration recovery](../../../docs/agents/implementation-iteration.md)
within this loop. Finish the bounded recovery and resume the assigned task;
a process improvement is not completion of the enclosing implementation.
When supervising long-running checks or delegated work, follow the
[waiting guidance](../../../docs/agents/implementation-iteration.md#waiting-and-delegation)
to avoid spending agent attention on unchanged work.

## Establish scope and baseline

1. Establish the outcome and acceptance criteria from the conversation or
   supplied document. For a ticket reference, read the repository's tracker
   guidance, fetch the ticket, and state its title. Save the full requirements
   and relevant clarifications outside the source diff, accessible to the
   reviewer. Record their source and version; conversation requirements need
   no issue reference. Resolve ambiguity that affects acceptance with the user.
2. Read [the shared review-and-fix procedure](../../../docs/agents/review-loop.md),
   which defines candidate validation and independent review requirements.
   Use its review record and snapshot rules throughout this workflow.
3. Before editing, record `HEAD`, index and working-tree changes, and relevant
   untracked files. Distinguish existing task work from unrelated user work,
   including when they share a file. Preserve the user's index and files.
   Capture a stable starting-state commit as the review base. Normally it
   represents the checkout before implementation, including unrelated edits.
   If task changes already exist, construct the base snapshot with those task
   changes removed only in the temporary snapshot, so review includes them.
   Record inclusions and exclusions; ask when ownership cannot be established.
   Use the shared procedure's `review_snapshot.py baseline` (or committed
   `validate`) before editing, then `candidate`/`validate` before each review
   and `compare` before acceptance. Save each helper receipt with the review
   record; the shared procedure owns manifests and command details.
   A supplied earlier baseline must likewise cover all task changes while
   excluding unrelated edits. Keep this base fixed through corrections.

## Implement and review

Implement the full task using the repository's development and validation
conventions. Apply the relevant skills, including example-driven development
for Lean claims and TDD when executable behavior needs runtime tests. Record
validation results and any limitations for the reviewer.

When implementation is ready, use the shared procedure's current-checkout
capture rules. Keep unrelated content at its baseline version in the snapshot;
preserve its live contents. Validate the captured candidate under the shared
procedure's validation rules before presenting it for approval; live-checkout
results alone may describe a different tree.

Start a reviewer subagent and give it the base and candidate SHAs, saved full
requirements, repository standards pointers, validation results, and review
record. Instruct it to use [code-review](../code-review/SKILL.md) with that
explicit spec and candidate, retaining its separate Standards and Spec
subagents. It coordinates the shared procedure and returns unresolved findings
to the main agent for correction. The main agent implements each correction
and supplies a new candidate and validation evidence; it does not recursively
invoke this workflow. Reuse the reviewer and finding record across rounds.

Apply the shared procedure's passing criteria and blocked outcome to this
whole-task loop.

## Finish

Apply the shared procedure's final candidate verification to the task changes
in the checkout, accounting for recorded unrelated exclusions.
Report the changes, validation results,
reviewed SHAs, and both review outcomes. Follow the user's instructions for
commits or publication; this workflow does not require either.

[Originator review](../originator-review/SKILL.md) is optional and can be invoked
manually in the originating session, including after this workflow completes.
Use the shared procedure's review-reuse rules: originator review adds direct
intent assessment, not another ordinary review loop. Route its required changes
through the existing loop before originator re-review. Originator participation
is not a completion gate unless requested by the user.
