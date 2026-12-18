# When an interpreted predicate can control a branch

For #1361 require an ordinary guard program and two laws. Its evaluation
must terminate on **every** representative of each input, and each returned
number must be one with a true proposition or zero with a false one.
The [contract](../../Applications/OracleComputation/Decision.lean)
uses Mathlib's partial recursive codes and [assemblies](../../SquareKit/Assembly.lean).
Invalid encodings impose no requirement. The carrier, representation and
target proposition stay explicit. Mathematical use of a proposition needs
no program.

## Translation and execution

A code tracking an input map must produce a valid representative of the
image. Precomposition therefore transports termination and partial
correctness separately. The second proof uses determinism of the tracker.
`twice` constructs the two composed calls in order. Reflection suffices
with an effective map back whose round trip preserves this predicate.
It need not recover the same name.

`branch` binds the test result to evaluation of the chosen code on the
original input. `effective` proves ordinary partial recursiveness by
computable selection of **code** followed by universal evaluation.
`select` identifies the resulting partial value under both laws. Its
decidability argument is for stating the comparison with a mathematical
conditional. Execution never calls it. The selected arm can still diverge.

`probe` tries Mathlib's bounded evaluator at successive bounds from zero.
[Sequential evaluation](../../Applications/Progress/Sequential.lean)
runs the test and then just the selected arm. `dispatch_iff` equates finite
return in either direction with membership in the partial result.
[Progress.check](../../Applications/Progress/Evaluation.lean) accepts a
proposed result and transition count given enough fuel exactly when the
independent evaluation judgment supports that result and count.
One transition tries one bound. The bound limits numbers and recursion,
so these counts measure neither host operations nor uniform latency.

## Separations

The [checked clients](../../Examples/EffectiveDecision.lean) cover the
following changes.

* A pair carries a tagged Boolean and an extra bit. Two projections
  remove the outer component and arbitrary numeric tag before testing the
  Boolean. Putting back a zero tag gives reflection. On the two canonical
  examples, successor and zero arms yield 7 and 0 in 16 and 4 probes
  respectively. Replacing zero by divergence still gives 7 on true and
  no finite return on false. The successor sees the original encoded input
  6. The decision laws cover every valid encoding, but the numerical arm
  result need not be invariant across encodings.
* Give both Booleans the sole name zero. The identity on elements is
  tracked from ordinary bits into this representation. Pulling the truth
  test back gives an ordinary decision. The shared name makes a uniform
  decision in the other direction impossible.
* For a represented partial computation, ask whether it returns at input
  zero. This is extensional. [#757's characterization](../../SquareKit/ProgramEvidence.lean)
  supplies enumerable finite positive evidence from admissibility.
  The specialization also gives an explicit primitive recursive verifier
  of a supplied bound and a separate certificate check for a proposed
  answer and cost. Success at some bound is equivalent to halting.
  At one probe, identity and a divergent program both time out.
  Even a computable budget chosen from the entire program would decide
  ordinary halting if it sufficed for all positive instances.
* Classical excluded middle and the classical total answer function are
  available. An ordinary decider would realize that function uniformly on
  program indices, contradicting [ordinary separation](../../Applications/OracleComputation/Separation.lean).
  In the richer setting, the [#792 second projection](../../Examples/SelectedObservation.lean)
  actually returns that answer using a halting oracle. Its answer is
  Boolean and one exactly for the positive case. This setting change
  cannot reflect general decisions to ordinary code.

These examples specialize the setting questions of #200 and #522. They
leave general evidence transformation and enumeration to #771 and #772.
There is no procedure here for discovering a decision program. Recheck
with `lake build Examples.EffectiveDecision` in the development shell.
