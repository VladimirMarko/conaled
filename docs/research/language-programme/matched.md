# Editing a transport proof on three surfaces

Keep all three routes for this fragment. Give callers a way to inspect
the ordered arguments and the selected earlier calls. The short files
reduced the cost of stating the problem in this example. All three
authors made exactly the same six argument changes when the two loops
exchanged roles. The checker caught deliberate mistakes that ordinary
endpoint checking allowed.

## Two tasks

Read each group left to right. A two-letter group calls v once.
The three points are x, y, z. The paths p, q, r travel around that
triangle in order. Both s and t are loops at y.

| Request | Route | Result |
|---|---|---|
| [Initial](../../../experiments/expressions/matched/first/request) | ps, t, ts, s, tq, r | B x |
| [Change](../../../experiments/expressions/matched/second/request) | pt, s, st, t, sq, r | B x |

Each of the six submissions passed on the first attempt. There were
zero syntax errors, semantic errors and repairs observed. Each author
rejected the proposed fixed-loop elimination on both submissions,
citing the varying endpoint in based elimination. The decision was
recorded without revealing its correctness. There was no occasion to
observe recovery using diagnostics. The change stage had the benefit
of the first success and its acceptance message.

| Surface | Initial / change setup bytes | Answer bytes each | Signature / body tokens each | Signature / body edits |
|---|---:|---:|---:|---:|
| [Embedded Lean](../../../experiments/expressions/matched/runs/first/lean/1/answer) | 3466 / 3227 | 717 | 211 / 50 | 0 / 6 |
| [slean](../../../experiments/expressions/matched/runs/first/slean/1/answer) | 2717 / 2478 | 177 | 55 / 29 | 0 / 6 |
| [Agda-like](../../../experiments/expressions/matched/runs/first/alike/1/answer) | 2797 / 2558 | 222 | 67 / 29 | 0 / 6 |

The setup column prices the materials available at each stage.
Only the request changed. The change also had the previous answer
and interaction history. Counts exclude the separate decision and
author report. All authors described having to track the two labels
despite their identical types. The Lean author passed the point
typing premises explicitly while leaving the point expressions
implicit as required by the starter. Each two-step call there repeats
the family and three point premises. Each single transport repeats
two point premises and uses the family through dot notation.

A [mechanical Lean alternative](../../../experiments/expressions/matched/pack.py)
bundles evidence with each path once. The resulting expression takes
34 tokens including its outer parentheses. It requires 95 tokens of
local bindings, the same signature as the ordinary answer and 227
tokens of reusable helpers. Both versions reduce to the independent
expansion. This is a setup tradeoff a library can change. It is not
a fourth author trial.

## What the comparison holds fixed

Follow the [prospective protocol](https://github.com/VladimirMarko/conaled/issues/117#issuecomment-7775505680).
A point of the base has an associated fiber. Starting with u in the
fiber over x, carry u around a path back to x. Compose single transports
and calls to the existing two-step map v. Then reorder loops at the
same intermediate point, keeping the declaration signature. The endpoint
still typechecks if the author overlooks the edit.

Each surface provides the same family and context roles as
[the reference comparison](dialects.md). In particular the chosen
transport and its computation rule come from the embedded calculus.
The judgment that the final term belongs to the fiber cannot identify
the requested path. The [independent expansion](../../../experiments/expressions/matched/compile.py)
walks the path from the inside out using each endpoint and transport
explicitly. Lean checks equality of the authored derivation with this
expansion by reduction. A [separate pass](../../../experiments/expressions/matched/spine.py)
checks the grouping into earlier calls because expansion forgets that
distinction. This pass, the parsers and the binding of file roles to
judgments are trusted. Agreement on this exercise establishes no theorem
about arbitrary programs.

The [grader](../../../experiments/expressions/matched/grade.py)
requires the same declared roles in a fixed order, spelled according
to each card. It limits the ordinary Lean body to the advertised names
and application syntax. The two readers enforce their own supported
fragment. These constraints help compare uses of an established API.
They limit what we can learn about proof search or more idiomatic ways
of organizing a development. All authors also answer the same question
about matching a loop with fixed endpoints. We record this decision
separately and withhold corrective feedback. The based eliminator varies
an endpoint. Using an unrestricted fixed-loop match here would require
an additional justification.

### Measurement

Each submitted answer is limited to 8192 bytes and 2048 source tokens.
The common scanner counts runs of ASCII letters and digits and individual
non-whitespace punctuation or other symbols. It splits subscripts and
other non-ASCII characters individually. The [counter](../../../experiments/expressions/matched/stats.py)
reports the declaration through the defining delimiter and the body
separately. For a change it counts unit insertions, deletions and
substitutions against the preceding accepted answer in each part.
Feedback has a 2048-byte cap. Each stage allows ten minutes and three
submissions, ending at the first success. The wrapper checks the deadline
at submission. The final check itself can finish later. Elapsed intervals
include dispatch, waiting and tool use. The checker duration excludes
launching the project environment. Concurrent sessions share the host.
No inference token cap or per-attempt model token counts were available.

### Exposure and setup

[The #116 comparison](dialects.md) was published before assignment.
We froze the harness and author materials at
[a8b042ca](https://github.com/VladimirMarko/conaled/tree/a8b042ca873f33fe89d37d285c26a440b77649da)
using Lean 4.35.0 on x86_64 Linux. An independent session then
specified two ordered paths and their required grouping. We checked
both references before assigning stage one. Each fresh author saw one
syntax, the supplied starter with the earlier map, its syntax card,
the [common instructions](../../../experiments/expressions/matched/guide)
and the first request. Each returning author retained their own context
and received the change after the first stage. File isolation relied
on instructions within a shared workspace. The repository guidance and
host instructions also occupy context. The reported setup bytes cover
the four task files only.

We used the local agent host with no additional paid API calls or training.
We requested GPT-6.3 Astra at high reasoning effort in three fresh
sessions. This records the requested configuration. Training exposure,
model snapshot and internal resource use were unavailable. The readers
are local experiments. Familiarity with Lean or Agda does not imply
exposure to these exact grammars. No human authored a trial answer
or intervened during a submission.

All authors reported prior familiarity with Lean or Agda-style syntax
and dependent transport. They also saw inherited coordination about
other dependent proof exercises. None reported seeing the assigned
answer. The independent setter supplied the two orders after the
freeze. Treat this as a transfer from a worked example with related
prior exposure. Familiar syntax may have helped authors adapt the
starter. It could also have led them to accept a fixed-endpoint
match. Here no author did so. The common framing of the question
and the explicit reference cards may explain success just as well.
With one author per syntax, a short repetitive change, mandatory
signatures and no unassisted arm, the trial establishes neither a
familiarity advantage nor the frequency of mistakes.

| Surface | Initial elapsed / check seconds | Change elapsed / check seconds |
|---|---:|---:|
| Embedded Lean | 30.48 / 1.11 | 13.25 / 1.08 |
| slean | 28.08 / 2.93 | 14.17 / 1.15 |
| Agda-like | 28.47 / 1.17 | 13.09 / 1.11 |

These are observations from local concurrent assignments. The start
timestamp has whole-second resolution immediately before dispatch.
The endpoint is the end of grading, before the final author report.
These intervals cannot establish comparative speed or human effort.

## Replay

From the repository root in the [development environment](../../../README.md#development-environment)
run

```sh
lake build SquareKit.Internal.DependentJudgments.ReferencePath
bash experiments/expressions/matched/replay.sh
```

The recorded Lean starter ended with a blank separator line. Replay
restores that final LF in temporary copies before comparing source and
generated declarations. The setup counts include the separator.

The [matrix](../../../experiments/expressions/matched/matrix)
rebuilds both references, the bundled alternatives and all six
answers. It checks generated Lean against saved submissions, checks
the [counts](../../../experiments/expressions/matched/counts) and
runs [three controls per syntax](../../../experiments/expressions/matched/negative).
A shorter correct example passes. Changing the loop order reaches
the same fiber but fails comparison by reduction. Moving the call to
v while keeping the expanded steps passes that comparison and fails
the grouping check. The controls are separate from author outcomes.
Replay checks artifacts. It cannot recreate agent behavior or time.
