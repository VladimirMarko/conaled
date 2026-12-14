# Splicing two edited documents in direct Lean

**I selected attempt 2.** For a change of this shape I would keep the
direct grammar available. It permits a small extension with one new
induction case and no new lowering work. Prefer it for this task if
independent replay confirms the obligations and comparing both submissions
shows less repeated work after client repairs. I have not seen the other
submission or established that cost comparison.

## What passed

I used the published baseline `414c2f899b238a3c910224db5aa8e1f6cad5ba9f`
and the supplied checker. Source locations here refer to the submitted
versions of `experiments/expressions/documents/rows` or to named external
clients at that baseline.

* `Edits.lean` lines 36–50 add `Edit.splice` and its equation in `act`.
  Both recursive calls receive the same local pair, including when a
  prior edit has already changed it. Taking their first and second
  components works for both ordinary words and rows. The five original
  clauses and the old trial remain intact.
* `simulate` lines 68–82 still covers every edit, arbitrary starting
  pairs and any map preserving the supplied append operations. The new
  case projects the two induction hypotheses at that same pair and
  combines the equalities with `Prod.ext`. Nested splices are included.
  `Rows.lean` is byte-for-byte unchanged. Its lookup law and `correct`
  specialize this proof at the identity plan.
* `Edits.lean` lines 84–93 retain both copy nodes in `newTrial`.
  `spliceRule` states the law for all children and documents.
  `newResult` uses it to prove that heading h becomes h ++ [1] and
  body b becomes b ++ [0], including empty words.
* `Stack.lean` lines 37–47 retain `end_to_end` for every edit, document
  and typed tail. `newRun` calls `execute (plan newTrial)` with the literal
  input and tail. `newChecked` uses `end_to_end` and `newResult` to prove
  the result is (([1,0,1],[1,0,0]),([0,1,1],())). The execution path
  still pairs projections with emitted suffixes and runs the compiled
  typed code via `Applications/Stack/WordCode.lean`. I checked the equation
  in Lean. I did not separately print or benchmark a machine run.

Counting physical lines including blanks, Edits gained 17 lines and 590
bytes, Stack gained 8 lines and 282 bytes. The three inputs together went
from 185 lines and 5,793 bytes to 210 lines and 6,665 bytes, all additions.
No imported declarations, target operations, options or library changes
were added. Direct Lean supplies the inductive type, recursor, distinct
field and bit types, proof tactics and inference. This host support is
part of the cost comparison.

## What the example can miss

Here is a paper control for independent replay. On the equal-word example,
feeding the first child's output to the second and combining the first
heading with the second body still gives the expected result. The first
child copied the heading into the body, and those words were equal on
entry. Even the correct all-input equation for this one tree could be
obtained by omitting both copies and just appending one bit per field.
Check the exact syntax separately.

Test a prefix that appends 1 to the heading and 0 to the body, followed
by `splice (copy B) (copy H)` on ([0],[1]). The splice receives
([0,1],[1,0]) and must return ([1,0],[0,1]). Feeding the first output
to the second gives ([1,0],[1,0]). Reading the original document twice
gives ([1],[0]). This one test distinguishes both errors. The reviewer
should also check the arbitrary-child law against an independent grammar,
recover the selected term, check the row simulation on arbitrary starts,
and verify the all-input compiled result with an arbitrary tail and the
actual nonempty-tail run. The submission alone supplies no independent
readback, audit or mutation check.

## Costs for existing clients

The following consequences are deductions from the source. External
clients were outside this submission and have not been recompiled here.

* `splice (copy B) (copy H)` exchanges the fields with empty suffixes.
  This refutes `Express.lean`’s `ordered` and the necessity of `Ordered` in
  `representable` and `all_inputs`. It refutes `Controls.lean`’s
  `impossible`. The row algebra itself survives, including
  `Ordered.thenDo`, membership, marker identification and the old
  sufficient construction `plan_realize`. Preserve the old classification
  on the five-constructor fragment. For the full language, add exchange
  to the three old seeds and reuse `appendAll` on each field. This
  realizes all four origin pairs with arbitrary suffixes.
* External exhaustive matches and inductions need a sixth branch.
  `Controls.lean`’s `writes` could count both children's writes by summing
  them if both branches count as attempted. This policy needs to be
  stated separately. Skip and a discarded heading write still have the
  same plan, so `lost` retains its original witness.
* In `author/Recover.lean`, the comparison must supply the extra handler
  and extend encoding, both round trips, generation evidence and
  readback. Recheck the typed-term and run comparisons in
  `Equivalent.lean` and replace the exchange exclusion in
  `ExamplesCheck.lean`. Old source texts in the expression route that
  apply handlers or generation proofs directly have an arity change.

## Alternative and decision boundary

The strongest case for the expression route is that the author can
choose handlers and an induction predicate with ordinary functions, a
useful capability when the intended language offers no native inductive
declarations. The baseline `author/edit.forms` exposes each proof choice.
If adding a sixth handler preserves that independence at comparable
total cost, this trial offers little reason to require native induction
in the smaller language. The direct route avoids restating handler lists
and a generation witness on every concrete tree. That advantage depends
on what authors must repeat and what the host already implements.

The smallest additional author test I would run is a late interpreter
counting attempted writes for arbitrary edited programs, including both
splice children. Require it to distinguish skip from a discarded heading
write while retaining existing compiled results. This tests the cost of
reusing syntax or polymorphic handlers after the grammar has stabilized.
It also rules out keeping only final rows. No general migration or human
productivity conclusion follows from my run.

## Timing and limits

All times are UTC on 2026-12-14, recorded to whole seconds.

| Stage | Time | Outcome |
| --- | --- | --- |
| Unchanged practice | 13:34:46–13:34:48 | Passed, three empty logs |
| Change first read | 13:38:57 | Start of measured authoring |
| Attempt 1 | 13:39:13–13:39:14 | Edits line 80 failed with two application type mismatches. Later modules did not run. |
| Attempt 2 | 13:39:23–13:39:25 | All three modules passed, three empty logs. Submissions frozen. |
| Source and diff check | 13:39:30 | Editable inputs match the preserved second attempt. |

The first proof placed both `congrArg` applications directly inside
`Prod.ext`. Lean expected equalities between the two whole splice
computations where the hypotheses concerned individual children.
Following the existing scope case, I bound each projected equality with
`have` before using `Prod.ext`. Only that branch changed between attempts.
I consulted the repository's elaboration guide on inferred intermediate
proofs. This was a type mismatch, with no resource timeout.

The checker was run through the repository development shell and
`lake env bash "$work/check" lean "$work" ATTEMPT` on Lean 4.35.0
with `-EhasSorry -j1`. There were two of eight permitted checks and
approximately 28 seconds from the first recorded reading to success.
Receipt preceded the first timestamp by an unmeasured interval. No
interruptions, extra compilation, delegation or help. Before disclosure I
had read the allowed baseline reports, implementations and selected
clients, and inherited unrelated repository coordination messages. I
had no prior role in this example and saw no hidden task materials,
solutions or other participant results. The coordinator reported that
the practice and reference checks had passed. Model configuration, cold
replay, independent validation, reviewer effort and the other route's
measurements are outside this report.
