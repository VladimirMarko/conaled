# What changes when we implement an oracle?

Fix the first projection of the pair of successor and a query. With the
query interpreted as addition of two, strict execution returns the same
number as skipping the query. Now implement that query using two calls to
a successor oracle. Finally supply successor directly. The result remains
the same but the count of external calls on every input goes **1 → 2 → 0**.

[ExecutionChoices](../../Examples/ExecutionChoices.lean) separates four
choices for [#1365](https://github.com/VladimirMarko/conaled/issues/1365).
These calculations have ordinary Lean clients. No inference procedure is
assumed.

## Model and implementation

Reuse the [relative language](../../Applications/OracleComputation/Core.lean)
on natural numbers. A setting specifies a partial oracle. A
[change](../../Applications/OracleComputation/Realization.lean) supplies
actual code in the new setting realizing the old oracle, including
undefinedness. The middle oracle is a shared index of adjacent changes.
Identity uses query itself. Association and both unit laws hold for the
witnesses, by the substitution laws. The representations here stay fixed.
An independent Mathlib program for the last oracle permits discharge to
ordinary partial-recursive code.

The plan gives the query policy. An implementation has to agree with its
partial result. There is no compiler from arbitrary Lean continuations to
relative code here. In particular `realize` retains the **source** interpretation
of the strategy. Running the same plan against a new primitive could change
the result.

For this example `initial_plan`, `intermediate_plan` and `final_plan`
expand the actual three relative programs under one left-to-right rule.
The first queries at n. The second queries at n and then at the first
reply, n + 1. The last uses ordinary arithmetic inside relative code.
`Expands.unique`, `calls` and `not_preserved` rule out a different charge
for the middle program under these rules. The last count precedes
`toOrdinary`. No instruction count for the Mathlib realization follows.

## Strategy and execution

A [plan](../../Applications/OracleComputation/Strategy.lean) is a
well-founded tree of requests with answer-dependent continuations.
The inductive run judgment retains the input and reply of every completed
call, in order, for a terminating execution. Forgetting the transcript
recovers precisely membership in the independently defined partial result.
The interpretation of straight-line code into plans respects that result.
There are no expansion rules for recursion or minimization. There is no
claim about prefixes of a stuck run, external scheduling or time spent in
the oracle.

For a fixed primitive and observation, inclusion of successful observations
composes. It survives postprocessing. In the first projection example,
`strategy_iff` characterizes exactly which views permit replacing the
demanded execution by the eager one when the query answers. Counts
distinguish them. Equality of answers therefore cannot reflect equality of
runs. Requiring a particular logged call and requiring zero calls each
admits a strategy. Determinism excludes a common one.

A total halting oracle presents a different problem from a diverging
query. The former allows eager execution in its own model. No uniform
ordinary implementation of the query exists, yet the
[ordinary first projection](../../Examples/SelectedObservation.lean)
works. With a diverging query, eager execution fails to return. In that
case even requiring every terminating transcript to belong to the empty
set succeeds. Totality of the oracle suffices for termination of every
plan. A plan may need substantially less.

## Which evidence crosses a boundary?

[RelationTransport](../../SquareKit/RelationTransport.lean) propagates
possible outcomes forward and sufficient requirements backward. For a set
of starting plans, `delivery` combines progress with a call bound on the
forward image. By the adjunction the bound is equivalent to requiring each
start to satisfy the pulled-back condition. Determinism lets a single
successful bounded run certify that condition at its start. Without progress
the universal requirement alone can be vacuous. Reversing a relation would
instead change the direction of its edges. Taking the image under that
converse asks for some acceptable output, which need not constrain the rest.

[RelationEvidence](../../SquareKit/RelationEvidence.lean) keeps the route
and payload. A forward consumer takes an output together with the input,
edge and input data. Its transpose takes the input and data and promises a
result for each related output and edge. Composition preserves the actual
middle witness. A proof that some intermediate point exists would not in
general supply that point as data. Neither transposition nor a backward
requirement computes an output witness from a bare input.

For example, `invoice` receives a permitted limit at the plan and a
particular transcript before erasure to the public answer. `bill_via`
shows the same computation can be supplied in two backward steps or
across the composite. With equal answers the bills can still differ.
Keeping only the answer would not let a later client reconstruct that bill.

For new clients, specify the observation before claiming a strategy
replacement. Transport the partial result by substitution. For additional
observations either carry suitable comparison laws or interpret and check
the resulting program again. The structural permissions for rewriting
programs are a separate question in #1362.
