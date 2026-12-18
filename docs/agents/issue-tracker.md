# Issue tracker: GitHub

Issues and specs live in GitHub Issues for VladimirMarko/conaled.
Use the `gh` CLI from this clone, or pass
`--repo VladimirMarko/conaled` explicitly.

When placing new work or coordinating related issues, consult the
[workstream index and organization guidance](../../README.md#workstreams-and-shared-components).
Use its links to find existing scope owners and related efforts; keep task
acceptance criteria and dependencies in the issues.

Before triaging issues, read the [canonical triage labels](triage-labels.md)
and use their five roles.

## Organizing long-lived workstreams

Use a workstream issue as a roadmap to the capabilities it needs. Give a task
the most specific existing parent that owns its acceptance criteria. Link other
workstreams in the body. Use blocker links for actual prerequisites. Create a
capability issue when several tasks share a mathematical or engineering goal
that needs coordination. A standalone task can stay directly under a workstream.

Review a parent around 70 direct children, counting open and closed issues.
[GitHub allows 100 per parent and eight levels of nesting](https://docs.github.com/en/issues/tracking-your-work-with-issues/using-issues/adding-sub-issues).
Group related work by purpose, including completed results. Record the current
links, check depth and move existing issues with their history and status intact.
Update the roadmap and verify the new parent links. At capacity, create the
capability separately, move its tasks, then attach it to the workstream.

## Reconcile affected issues

Within the [task's authority](task-authority.md), routinely reconcile affected
issues with findings from the work. Update changed assumptions, scope and
dependencies so the tracker reflects what remains. Put actionable follow-ups
under existing scope owners, or create linked issues when no existing owner fits.
Create issues when needed, with no ticket quota; recording new scope does not
authorize implementing it.

## Operations

- Create: `gh issue create --title "..." --body-file <file>`.
  Write multiline bodies to a temporary file first.
- Read: `gh issue view <number> --json number,title,body,labels,comments`.
- List: `gh issue list --state open --json number,title,body,labels`.
  Add label filters as needed and paginate when all results are required.
- Update a body: `gh issue edit <number> --body-file <file>`.
- Comment: `gh issue comment <number> --body-file <file>`.
- Apply or remove labels: `gh issue edit <number> --add-label "..."`
  or `--remove-label "..."`.
- Close: `gh issue close <number>`.
- Link a child: `gh issue edit <parent> --add-sub-issue <child>`.
  If sub-issues are unavailable, add the child to a task list in
  the parent and put `Part of #<parent>` in the child body.

When a skill says "publish to the issue tracker", create a GitHub
issue. When it says "fetch the relevant ticket", read that issue.

GitHub issues and PRs share a number space. If a reference is
ambiguous, resolve its type before acting.

## Pull requests as a triage surface

**PRs as a request surface: no.**

## Wayfinding

For `/wayfinder`, use one issue labelled `wayfinder:map` for the
Notes, Decisions-so-far, and Fog sections. Link child tickets as
sub-issues and label them `wayfinder:<type>`, where type is
`research`, `prototype`, `grilling`, or `task`.

Represent blockers with GitHub native issue dependencies:
`gh api --method POST repos/{owner}/{repo}/issues/<child>/dependencies/blocked_by -F issue_id=<blocker-db-id>`.
Fetch the database ID with
`gh api repos/{owner}/{repo}/issues/<number> --jq .id`.
If dependencies are unavailable, record `Blocked by: #<number>`
in the child body.

Select the first open, unassigned child in map order whose blockers
are all closed. Claim it with
`gh issue edit <number> --add-assignee @me`.
On resolution, comment with the result, close the child, and add
a summary and link to the map's Decisions-so-far section.

## Imported textbook references

Bare `#N` always denotes this repository's GitHub issue/PR namespace, including
four- and five-digit numbers. Qualify historical textbook tickets as `VFA-2`,
`PFDS-2`, `FDSA-1` or `INT-32`; never infer lineage from a numeric range.
Use the [reference registry](../history/textbooks/issue-lineages.md) to resolve
legacy commit messages. New work and commit trailers use real GitHub owners;
book prefixes retain provenance without creating additional live trackers.
