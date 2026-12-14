# Direct Lean author report for #974

Keep direct Lean available for observation changes on this program class.
Retain the expression route for authors using its existing combinators.
I saw no need for a new semantic operation in this trial. I have no
independent evidence about the other author's performance.

## What checked

Both suffixes passed the supplied checker on the first attempt. The only
edits from practice to change were the two definitions on lines 5–6.
Practice exchanges the arguments to the existing push operation. The
change uses `List.tail w ++ [red]` and `w ++ [red, blue]`. Tail discards
the first bit and leaves an empty list unchanged. Using the underlying
list operations directly makes this small but couples the author to the
representation of Word.

Both answers use [red, blue] and [blue]. Both finish in blue and project
to [blue] after deletion. By hand, swapping yields [blue, red] and [red].
The change yields [red, red, blue] and [red, blue]. Submitted checks the
equal projections and the inequality by kernel decision, then derives
exact mapped runs via Contract.exact_runs. These words never apply the
private operation to nonempty input. Replacing tail by the identity
would pass this separation too. The coordinator's independent all-input
comparison is essential and its outcome and cost are outside this report.

The statement follows Contract.Wanted in order, including arbitrary
answer, failure, choice, generated term, relation and both step premises.
The same proof uses two local abbreviations, no extra declarations and
six cases of the generation principle. Related continuations handle
values and, after applying each step premise, both events. Failure uses
reflexivity. The existing user_branch and user_compose handle choice and
binding. This reuse is evidence for keeping the expression library.
Expanded.lean lines 253–265 already supply the proof pattern for erasure.
An author still has to reconstruct the general argument once. The
step premises absorb the change, so this trial tests no new proof case.
A generic theorem parameterized by both updates could remove that
reconstruction for future clients. I did not implement or test it.

## Conditions and limits

I used baseline b4266afd, the brief, checker, common contract and example
translation, repository guidance, my own practice answer and the released
change. The change was unseen until after practice. I inherited unrelated
coordination messages. No setter reference, other answer, repair advice,
library additions, new imports or resource adjustments. Shared examples
and the existing generated Lean module are substantial preparation.

All times are UTC on 2026-12-14. The first practice clock sample followed
initial onboarding and brief reading. Measured setup ran 11:27:01–15,
editing 11:27:15–26 and checking 11:27:26–33 (attempt-fdkkWyfF).
Change reading, planning and editing together ran 11:28:55–11:29:00,
with the scripted substitution within the final clock second. Checking
ran 11:29:00–07 (attempt-EQKa31OW). Both attempts retain sources and
diagnostics. Only baseline unused-variable warnings observed. No repairs.
Checks include project shell startup and six Lean modules with one worker.
No translation step for these suffixes. Baseline preparation, isolated
proof time, model configuration, independent audit, reference equality and
controlled replay measurements are unavailable here. These are author
observations for one task, with no human productivity inference.

For a next test, require a checked witness that exercises nonempty
deletion, such as [blue, red, blue] versus [blue, blue] with the two
exact outputs specified independently. The former should give
[blue, red, red, blue] and the latter [red, blue, red, blue]. This
proposed test distinguishes discarding the oldest bit from discarding
the newest even when the current separation succeeds.
