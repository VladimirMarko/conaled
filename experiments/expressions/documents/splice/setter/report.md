# What a splice must preserve

**Retain the source program alongside its row summary.** My provisional
choice for repeated grammar changes is the direct Lean version. The
existing expression reader also sufficed in my feasibility check. Its
strongest advantage is that one file exposes the operation arguments,
induction principle, proof cases, lowering and run for inspection.
For this change I found more work keeping the operation arguments and
generation evidence synchronized. I would reconsider if independent
authors saved work across changes including the external readback
proofs. This report precedes their results.

## Why this operation

Two editors each receive the incoming document. One supplies the final
heading and one supplies the final body. A child can read and overwrite
either field. The two interpretations need to agree on which input
each child sees, including within a sequence. No scheduling, timing or
attempted write count enters the observation. This differs from the
single restored field, relative focus, saved clips, style and row
exchange tests in the published workflow. The selected tree has no
exchanged origins.

The exact task is in `change.md`. I chose the copies deliberately.
In `Reference.lean`, `leftPass` returns `(h ++ [1], h)` and `rightPass`
returns `(b, b ++ [0])`. The independent specification `splice`
keeps the first and last of those four words. Three controls separate
obligations.

* If the right child receives the whole left result, the returned body
  becomes `h ++ [0]`. On two words `[1,0]` this passes. On heading
  `[1,0]` and body `[0,1]` the correct body is `[0,1,0]` and the
  faulty one is `[1,0,0]`. See `misleading` and `separates`.
* In `nested`, splice the correct selected action with the right child
  on `([],[1])`. Feeding either branch's result to the other in the
  outer splice changes the expected `([1],[1,0])`. A generic rule for
  arbitrary children matters even if one particular tree passes.
* A program dropping both copies has the correct final words **on all
  inputs**, by `sameResult`. A reviewer must inspect the selected tree
  separately. The typed term alone cannot distinguish the dropped
  copies after lowering.

The reference gives a typed target directly using just the input
projections and two append instructions in `code`. The theorem
`compiled` covers every pair of finite bit words and every typed stack
tail without premises. It uses `Applications/Stack/WordCode.lean`,
`execute_eq`. Both `sample_run` and `witness_run` preserve the extra
word `[0,1,1]`. I checked the literal outcomes through this theorem
and evaluated the two stack runs. This validates the reference. A
reviewer still needs to connect each submitted lowering and actual
run to its requested meaning. Equality of terms with my particular
target is useful extra evidence if it holds.

## What follows and what needs migration

In `experiments/expressions/documents/rows/Edits.lean`, `simulate`
requires a function preserving append. Mapping over a pair projects
componentwise. The two child equalities at the **same** input therefore
give the splice case directly. In `author/edit.forms` the corresponding
premises are two instances of `Good` at the same arbitrary rows and
document. They suffice by projection and pair equality, already
exported in `Examples/WordLibrary.lean`. Splice imposes no additional
condition on append. The reference checks the derived law that taking
both fields from the same edit gives back its result. The law concerns
actions. Identifying those two trees would lose information requested
by the readback test.

For expressions the sixth argument changes the type of the program
and each constructor definition. A generator case must also be threaded
through the existing witness and induction. Retain the proof about
whole programs. When adapting `author/Recover.lean`, add a sixth case
to `recover`, `encode`, generation, both round trips and `readback`.
A well typed function over carriers alone supplies no such round trip.
For direct Lean every external exhaustive induction and recursion
needs inspection, including `writes` in `rows/Controls.lean`. Both
versions can reuse the lowering and arbitrary tail argument because
the two output rows have the same format as before.

One external obligation changes mathematically. Splicing a copy from
the body with a copy from the heading exchanges origins. Thus
`rows/Express.lean`'s `ordered`, `representable` and `all_inputs` and
the exclusion in the old controls cannot stand unrestricted. For any
two desired origins, choose those sources for the two copies, then
append the desired suffixes with the old `appendAll` operations.
This is a paper reconstruction for arbitrary rows. Restricting the old
converse to the old fragment would preserve its original use. I did
not rebuild those external clients. Keeping only the two result rows
would make the new operation a pair of projections, at the cost of
giving up exact tree recovery. For callers needing the selected edits,
the smallest next comparison is to update an exhaustive external
interpreter and the expression readback together, then measure which
evidence has to be repeated.

## Evidence and limits

I inspected revision `414c2f899b238a3c910224db5aa8e1f6cad5ba9f`,
the workflow reports, probes, controls, editor implementations, reader
and exports. The coordinator supplied the brief, setter instructions
and checker. I inherited unrelated coordination messages. I had no
prior involvement in this task, saw no other submission or report,
received no author advice and used no outside assistance. The two
private feasibility checks share one setter and one design. Operator
configuration and model diversity are unverified.

On 2026-12-14 UTC I inspected the sources from about 13:34, selected
the operation by 13:35:27 and checked the reference at 13:35:58.
The first run failed to parse two namespace openings on one line.
Separating them passed at 13:36:06. Unchanged practice copies passed
by 13:36:10. The baseline acts on words and rows by changing the
append function. Lookup preserves append by associativity. The old
sample is `user_exampleRun` in expressions or `execute (plan trial)`
at the marker with a single word tail in Lean.

I saved the request at 13:36:30. I checked private trial versions of
both routes from 13:36:58 to 13:37:10. Expressions passed on attempt
1. Lean attempt 1 inferred the whole splice as the argument of the
projection equalities in `Prod.ext`. Naming the two child equalities
first passed on attempt 2 at the same resource limits. My direct
copy added 22 lines and 851 bytes across the three files. My expression
copy added 54 lines, removed 12 and grew by 2352 bytes. These are
physical source deltas measured by Git and byte counts. Neither
includes the reference, old external clients or reviewer work. These
checks establish feasibility within eight checks and 30 minutes for
the setter. They give no independent productivity or performance
measurement.

I used the project shell, prepared dependencies and Lean 4.35.0.
For each private copy I ran the supplied checker from the root as
`lake env bash "$check" "$route" "$copy" "$attempt"`, using practice
first. For the standalone reference, with the working directory set
to a copy containing the file inside `lake env bash`, I ran
`lean -EhasSorry -j1 -o Reference.olean ./Reference.lean`.
At 13:37:20 I checked an importing client with the same flags and
local module search path, evaluated `run sample` and `run witness`,
and printed axiom dependencies. The reference stack proofs use
`Quot.sound`. The other reference theorems report no axioms. This
was a focused check. No exhaustive integrated audit, proof of the
reader, independent submission review or external runtime test was
performed by the setter.
