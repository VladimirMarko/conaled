# Can framing supply a missing point on an ordinary binary stack?

Design challenge for [#1054](https://github.com/VladimirMarko/conaled/issues/1054)
in the language programme. Use conaled at
`2d963012b771dd40358b104ebe652c2f21a06165`. The parallel #1046 and
#1053 work does not inform this comparison. Read the issue and inspect
`experiments/expressions/capability/{Frames,Point,Context,Client}.lean`,
the author project in that directory, the capability report and other
relevant definitions. Paths in assessments refer to this commit.

The user wants authors to be able to supply interpretations and ask what
the mathematics permits. Consider keeping the target as binary words
with append and two independently adapted arguments. The output is
decoded by one fixed procedure without the source or any request-specific
side channel. Compare the complete-frame approach with the existing
literal interpreter, the extra slot and a target point. Distinguish
input adapters, observations and laws. Preserve the ordinary route.
Test arbitrary nesting, continuations, saved tails, empty words and
identical payloads. Avoid expanding a decoder into another source evaluator.

Three perspectives test different risks.

* **Limits**. Investigate necessary conditions, in particular a common
  encoding for both positions, optional decoding and the exact hypotheses
  behind any impossibility claim. Look for alternatives and discriminators.
* **Interface**. Examine the application to the installed author project.
  What abstract contract suffices and can it be derived? Check that it
  gives meaningful composition, accessible to future authors, with clear
  evidence and trust boundaries.
* **Cost**. Investigate alternative encodings over the original alphabet,
  construction, decoding, copying, online operation, reuse and comparison
  with competing implementations. Look for costs concealed by an abstraction.

Each assessment is independent, with fresh context. Record prior exposure
and distinguish paper arguments, inspected evidence and executed tests.
Use local evidence and optional private scratch experiments in the assigned
directory. No shared builds, repository edits, coordination or issue updates.
Include a recommendation, strongest reason to retain, concrete concerns,
smallest useful alternative, validation limits and a discriminating test.
Only the report will be published. Make it self-contained.
