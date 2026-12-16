# Recovering one expression from ambiguous calls

Suppose `x` becomes `n` twice. Let `y` become `S(n)` on the first call and
`D(n)` on the second. Here `S` is successor and `D` is doubling. Which
expression gives `S(S(n))` and `S(D(n))`?

* The first call admits `S(S(x))` and `S(y)`.
* The second admits `S(D(x))` and `S(y)`.
* Only `S(y)` works for both. Its outer successor supplies a predecessor
  for the [packet obligation](unknown.md).

Both calls lose information. They lose different information. A call by
call test requiring disjoint images would reject this example.

## Which calls suffice?

Every expression is a word of constructors over one variable. For a
nonempty family of substitutions, [separated_iff](../../../experiments/expressions/jointindex/Joint.lean)
gives the exact condition for all inputs to be recoverable from their joint
images. No two different variables may have images connected by **one
fixed outer word** in every observation, including the empty word as a
possible connection. Cancel matching constructors. Different constructors
already disagree on any observation. When one side reaches a variable,
the residual word on the other side would be just such a connection.
With the same variable, comparing depths in one observation forces the
residual word to be empty. Conversely a connection supplies a collision.
In the [example](../../../experiments/expressions/jointindex/Collision.lean)
the required word would have to be both `S` and `D`.

For one particular problem the family needn't separate every pair.
Given an ordered list of possible variables and at least one exact unary
sample, [candidates](../../../experiments/expressions/jointindex/Candidates.lean)
tries [unary inversion](../../../experiments/expressions/unknown/Recover.lean)
once per listed variable on the first sample. It checks surviving proposals
against the remaining samples using the faithful syntax code. This finds
exactly the solutions with a listed leaf. Distinct listed leaves give
distinct proposals. An incomplete list restricts the claim.

[Uniform](../../../experiments/expressions/jointindex/Uniform.lean) requires a
packet payload for **every** unary instantiation. Assigning the bare variable
everywhere forces an outer successor. Conversely that constructor gives
a predecessor that specializes everywhere. In the example with observations
`S(n)` and `S(D(n))` and corresponding images of `y`, both calls admit
payloads. Only the variable `y` passes both syntax checks, and it fails
the uniform requirement. [Signals](../../../experiments/expressions/jointindex/Signals.lean)
also exhibits two substitutions whose numerical outputs cannot distinguish
the two variables on any natural input, while exact matching selects one.

[Classification](../../../experiments/expressions/jointindex/ChoiceReport.lean)
separates incompatible samples from matches lacking a uniform payload.
Otherwise it returns the unique productive solution or two distinct
productive alternatives, assuming a duplicate-free candidate list.
[Question.answer](../../../experiments/expressions/jointindex/Question.lean)
uses both Boolean leaves and turns a computed singleton into a uniqueness
theorem. This procedure relies on the unary grammar and exact observations.

## What did the author still have to do?

We fixed the two substitutions, examples and help before a separate
setter chose the [request](../../../experiments/expressions/jointindex/request).
After the trial, the proof of `distinct` switched to Mathlib’s
`List.Nodup.filterMap`. The computation and the author submissions are unchanged.
The observations share a nine-symbol context `C = S D D S S D S D S`
from outside in. The last operation in the first sample can come from
`C(S(x))` or `C(y)`. In the second it can come from `C(D(x))` or `C(y)`.
The authors had to write the actual term, prove uniqueness among
productive solutions and explain the alternatives.

| Route | Supplied bytes | Inspection bytes | Submitted Lean bytes | Lean launches | Rejected submissions |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Manual](../../../experiments/expressions/jointindex/manual/Trial.lean) | 2,555 | 0 | 558 | 2 | 0 |
| [Computed](../../../experiments/expressions/jointindex/computed/Trial.lean) | 2,289 | 190 | 373 | 3 | 0 |

Supplied bytes cover the common guide, starter and request plus each
route's card and example. Both authors submitted once. Each received
the same 16-byte success message after Lean checked the submission
and a separate [intent check](../../../experiments/expressions/jointindex/Intent.lean)
against the setter's expression. Counts exclude setup, reporting,
coordination and precompilation. The computed author first compared
the symbols by hand, then used one [inspection](../../../experiments/expressions/jointindex/inspection)
to confirm the variable placement. Both transcribed the expression and
inferred the constructor spelling. The manual route reused joint
injectivity, split the cases, and supplied the productive witness by
reflexivity. The computed route reused one classification proof.

This was one matched pair of fresh assignments requesting GPT-6.3 Astra
at high reasoning effort, up to three submissions each, stopping at
first acceptance. Both reported Lean familiarity and prior coordination
about similar constructors. Neither reported seeing this exact problem.
The smaller submission came with a shorter example and an extra launch.
These counts establish neither a time saving nor a model comparison.
There are no independent token or serving configuration measurements.
Keep the report available for inspection. A caller who already knows
the candidate can use the theorem directly.

## Replay

With the repository environment active and Lean 4.35.0, run
`bash experiments/expressions/jointindex/replay.sh` at the project root.
The [driver](../../../experiments/expressions/jointindex/replay.sh) checks
the library, examples, recorded displays and both submissions. Example
and challenge define separate tasks. Each answer has its own import
environment. Replay checks saved work and does not repeat the author trial.
