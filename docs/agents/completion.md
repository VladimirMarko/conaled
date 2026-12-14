# Completion and publication

Completion means the requested deliverable has passed required validation and
review and been delivered within the [task's authority](task-authority.md).
A validated and reviewed local deliverable completes a local assignment;
publication is required only when selected or explicitly authorized as part of
the requested outcome. Keep affected issues accurate within the authorized scope.
When the full completion workflow is selected, after required validation and
review pass, normally commit the completed work, integrate it into `master`, push
`master`, and close completed issues with comments summarizing the result,
validation and follow-ups. Carry these steps through without another permission
request, within the selected scope and permissions. Review and deliberation can be
intermediate phases; normally finish authorized publication and issue closure
before ending the turn.

If a concrete reason prevents a step, report that reason and what remains.
Preserve unrelated user work and obey explicit instructions to defer publication.
Unfinished scope stays open; separately tracked extensions do not prevent closing
a completed deliverable. If required publication is blocked, keep that deliverable
open and continue independently authorized issue maintenance with its status clear.

For new or changed reusable constructions, including moves and removals of
linked clients, check [index maintenance and review](../constructions.md#maintenance-and-review)
before finishing.

The [implementation workflow](../../.agents/skills/implement/SKILL.md) owns review
coordination, including reuse when originator review is requested. Follow the
[tracker guide](issue-tracker.md) when commenting on or closing issues.

## Cross-host integration

Coordinate overlapping assignments through the shared issue or an explicit
handoff. Worktrees and the acceptance lock coordinate only within one clone.
Keep local validation outputs and review snapshots on the validating host.

Before integrating, run `git fetch origin master` and
compare the candidate with `origin/master`. Include the remote tip in the
published history. If integration changes the candidate, repeat the applicable
[validation and review](review-loop.md#validation-of-the-candidate) for the
integrated commit. Verify acceptance against the exact candidate before
publishing. Push normally. If another host wins the race, fetch and reconcile
again without force-pushing or discarding either host's work.

## Commit messages

Use Conventional Commits: `type(scope): description (#123)`.
The scope is optional; the trailing issue number is required when an issue applies.
Example: `docs: clarify agent guidance (#123)`.
