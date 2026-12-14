# What should a replayable source acceptance proof certify?

Consider [#1024](https://github.com/VladimirMarko/conaled/issues/1024)
against commit 455e9549af677441cb30d77261788f10cef1dd31.
Vladimir wants a language with transparent derivations, an independent
ordinary route and a small general semantics. The issue asks to remove
the free validation and choice premises of one real execution result
when the inputs have already been captured. The extent of the trusted
boundary, the presentation of evidence and the design are open.
The complete request is in the task record. Coordinate conceptually
with #481, #489, #970 and #907.

Use the published [first validator](../../../docs/research/language-programme/correspondence.md)
and its client for the scoped words project. The candidate is to quote
the actual bytes and relevant environment records as data and establish
the selection through kernel reductions or producer-supplied checkable
derivations, sharing results as useful. Compare with checking token
boundaries, grouping and the later declaration agreements separately.
Can a smaller representation preserve the same observations? What would
break the claim? Keep ordered explicit references even in proofs. Test
real changes of text and of meaning and distinguish dependency changes
from direct wrapper changes. Separate costs of producing, checking and
using the result. #970 (846b2edd) and SquareKit/Internal/GraphArtifactEquality.lean
are relevant prior work. #1025 has concurrent drafts that should be
excluded from the assessment.

* Contract. Identify precisely which observations must be indexed, which
  obligations can be discharged in Lean and what the client can infer.
  Find a discriminating example or an unsound shortcut.
* Engineering. Probe the first realistic bottleneck in checking actual
  bytes or structural agreement. Compare feasible evidence sizes, limits,
  sharing and costs. Seek a small reproducible test.
* Alternatives. Compare routes that could preserve the required observations
  at a smaller proof cost or with less trust. Check existing techniques
  before proposing new machinery. Give an actionable alternative or a
  counterexample.

Work independently, inspect the pinned files and relevant guides. Use
small private experiments with existing dependencies and Lean budgets.
No shared builds, checkout changes, external edits or reading other
assessments. Each reviewer writes one separate report in the assigned
directory suitable for publication. State prior exposure, strongest
case for retention, evidence, concrete alternative, tests, limits and
uncertainties. Cite primary sources for external claims. Separate proved,
measured and conjectured results.
