# Recovering an ongoing task

Use the existing [review record](review-loop.md#candidate-and-record) for
a task that crosses sessions, owners or compactions. For a small uninterrupted
change the ordinary requirements, finding record and receipts suffice.

## Checkpoint

Keep a private directory under the common Git directory, for example
`conaled/tasks/<issue>-<unique-id>/`. Restrict access to its owner. Keep one
writer per task. Use a new numbered note for each handoff, correction of scope,
hold or external action. Write to a temporary sibling and rename the complete
note into place. Keep the previous note and link unchanged evidence. Record
pending actions **before** dispatch and their result afterwards. A minimal
note can be a few lines with these fields.

| Field | What the next reader needs |
|---|---|
| Request | Dated authority, frozen requirements and amendments, mathematical claims, original observations and negative controls |
| Scope | Branch, worktree, included paths, exclusions, dependencies, owner and current assignment |
| Priority | Relative scheduling preference |
| Permission | Authorized actions, conditions, holds and the instruction that changes each condition |
| Execution | Queued, active, paused or delivered, outstanding work and next permissible step |
| Evidence | Base, candidate, manifest, receipt paths, validation commands and logs, both review outcomes, finding IDs and resolutions |
| Delivery | Pending and confirmed commit, push, issue updates, follow-ups, links, remaining reconciliation and any handoff destination |

Keep separate rows for independent tasks. A high-priority successor conditioned
on completion of earlier work stays queued. A pause applies to its stated
scope. Creating an issue or recording a priority grants no execution authority.

## Resume

1. Check the latest user messages and active assignments first. A new stop
   supersedes an earlier handoff even during transfer. Check again before
   starting work or sending anything externally. Preserve unrelated progress.
2. Read the latest complete note and its amendments. Investigate partial
   writes or missing evidence against original instructions, current owners
   and actual state. An older note cannot establish that a later hold expired.
   Resolve uncertainty for the affected action before proceeding.
3. For an ongoing candidate check, [inspect status](../candidate-verification.md#check-status)
   on the original host before retrying. Compare branch, HEAD, remote tip,
   index and working files with the note.
   Preserve other writers' changes. Follow the [review reuse rules](review-loop.md#reuse-across-review-entry-points)
   for changed inputs. Give replacement reviewers the same full scope, primary
   evidence and outstanding findings. Restore missing evidence or rerun the
   affected check before relying on it.
4. Reconcile pending actions with Git history, existing sessions and the
   [tracker](issue-tracker.md) before retrying. For instance, after a lost push
   response check remote ancestry, then look for the commit on the issue and
   search for existing follow-ups. Resume at the first unconfirmed step.
5. Update owner, remaining obligations and next action. If ownership is stale,
   establish who is still active before taking over. Follow the
   [completion guide](completion.md) through reconciliation.

This is a human and agent procedure. The snapshot helper checks content and
receipt ownership, and the verifier checks its recorded inputs. Neither
enforces permission, writer exclusion across tasks, or exactly-once delivery.
Keep evidence through acceptance and handoff. Afterwards retain any necessary
recovery references, [release owned snapshot refs](review-snapshot.md) through the helper, and
remove disposable logs and notes when no longer needed. Publish only the
appropriate result summary. Local files can disappear with the clone.
