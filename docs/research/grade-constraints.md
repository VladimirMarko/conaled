# Checking usage grades for a linear update

[The two-pass example](../../Examples/AdjointModes.lean) doubles an unrestricted
offset and adds it to a linear input. Its expansion uses the offset twice
and the input once. Replacing the two occurrences of the offset by the input
would violate linearity even though all payloads are natural numbers. Can an
author omit intermediate usage annotations while retaining this distinction?

## A small independent specification

Consider straight-line expressions over a linear token x and an unrestricted
offset u. A literal zero uses neither input. A variable uses itself once.
Addition combines the uses of both operands, even if they denote equal numbers.
An annotated repeated use scales both counts by the annotation. Interpret
repetition as a pure sum of that many copies, with zero copies yielding zero.
This is a model of occurrence accounting for the expanded update. A linear
token must occur exactly once in the final expression. No mode promotion,
general application, recursive binding, effects or resource transfer is inferred.

Use the ordered semiring of natural numbers with ordinary addition,
multiplication and equality constraints on the two counts. A grade variable
ranges over {0,1,2}. Only assignments are bounded. For instance nesting two
doublings produces four uses. Conjunction means satisfying both the linear
requirement and the specified offset count. Expected counts may depend on
universal parameters. These occurrence counts differ from the resource degree
in [AdjointModes](../../SquareKit/AdjointModes/Resources.lean), where a shifted
offset has degree zero however often it occurs. The existing permission,
independence, degree preservation and compiler proofs remain necessary.

Fix a vector of existential annotations before choosing any universal
parameters. Explicit checking tests one supplied vector against every
parameter valuation. Inference asks whether some single vector works for
all valuations. A counterexample refutes one vector. Only exhaustion refutes
all vectors. With e holes and a parameters there are at most 3^(e+a) pairs.
A complete traversal decides this fragment since each expression is finite
and the two count equations are decidable. The first witness need not be
principal. In the expression x + p·u + q·u at offset count two, (0,2) and
(2,0) are incomparable and their only common lower bound fails.

## Trust and ownership

The experiment runs outside Lean. A proposed annotation can be rechecked
against the original expression, context and expected counts. A false answer,
interrupted run or invalid assignment cannot discharge an obligation. Before
Lean could consume a positive result, a checker would have to bind the exact
typed source and scope, prove constraint generation correct for its structural
rules, check bounds and every universal instance, and reconstruct the relevant
typing derivation. A negative certificate would additionally need complete
coverage of all assignments with checked counterexamples. Neither a Python
return value nor a solver exit code supplies these proofs.

[OwnedHandle](../../SquareKit/OwnedHandle.lean) tracks transitions of identified
handles. A permission fraction describes authority over one resource. Two
halves on different arrays add to one numerically but cannot authorize a
write to either. The existing [ledger](../../experiments/graded-ownership/probe.py)
checks live handles and equal resource identity before combining permissions.
No equation on use counts establishes this provenance.

## Where the solver enters

The [Granule tutorial](https://granule-project.github.io/granule.html) pairs
bidirectional checking with Z3. Its `dup` example gives a boxed argument
grade 2. I inspected the Haskell sources at
`85a463f18914353669ff291677c47190fff43b23`, without running Granule or Z3.

- [Application synthesis](https://github.com/granule-project/granule/blob/85a463f18914353669ff291677c47190fff43b23/frontend/src/Language/Granule/Checker/Checker.hs#L1349-L1410)
  synthesizes the operator and checks the argument against its domain.
  With `GradedBase`, the resulting usage context is the operator's context
  plus the argument's context scaled by the arrow grade (default 1).
- [Graded lambda checking](https://github.com/granule-project/granule/blob/85a463f18914353669ff291677c47190fff43b23/frontend/src/Language/Granule/Checker/Checker.hs#L517-L568)
  checks the body against the expected codomain.
  [Context comparison](https://github.com/granule-project/granule/blob/85a463f18914353669ff291677c47190fff43b23/frontend/src/Language/Granule/Checker/Checker.hs#L1928-L1974)
  rejects an unused linear binder directly. An unused discharged binder
  generates a grade-specific `ApproximatedBy` comparison from zero to its
  allowance. The grade algebra determines that relation.
- [Equation checking](https://github.com/granule-project/granule/blob/85a463f18914353669ff291677c47190fff43b23/frontend/src/Language/Granule/Checker/Checker.hs#L190-L210)
  calls [solveConstraints](https://github.com/granule-project/granule/blob/85a463f18914353669ff291677c47190fff43b23/frontend/src/Language/Granule/Checker/Checker.hs#L1841-L1890).
  [provePredicate](https://github.com/granule-project/granule/blob/85a463f18914353669ff291677c47190fff43b23/frontend/src/Language/Granule/Checker/Constraints.hs#L39-L160)
  skips trivial predicates. Otherwise it encodes scoped variables and
  predicates for SBV and calls `proveWith` using the default SMT configuration.
  Here unsatisfiability of the counterexample query means validity. Timeout,
  other unknowns and proof errors have separate result paths.

[Mixed linear and graded logic, v2, p. 14](https://arxiv.org/pdf/2401.17199v2#page=14)
relates derivation equality to equality in models. Those theorems provide no
search algorithm or time bound for grade inference.
[Functional Ownership through Fractional Uniqueness, §5](https://doi.org/10.1145/3649848)
uses fractions to express access to a borrowed value. Counting uses alone
cannot identify which value a permission concerns.

## Matched comparison

I would keep explicit checking in the compiler. Bounded enumeration is
useful as an offline suggestion for small holes. In the doubled offset
case it repairs the wrong annotation 1 with 2 after three valuations.
In `sum8` it saves eight annotations but examines 6,561 assignments versus
one. At nine holes it stops without an answer even though the all-twos
annotation works. This family deliberately puts the unique solution last
in lexicographic order. It exposes a cost of blind enumeration, without
predicting performance of better search orders, algebraic simplification
or SMT. The first further experiment worth doing for a client with many
holes is to prune partial sums that cannot reach the requested total.
Require the same quantifier order and compare against exhaustive answers
on small instances before expanding the bound.

[Recorded measurements](../../experiments/graded-ownership/results.csv)
come from CPython 3.13.15 on Linux 6.18.58, Intel Core i9-14900HX, with
other processes active. Run the command below in the project environment.
Each row discards one warm-up and takes separate medians of eleven wall
times in nanoseconds. The clock and Python call overhead matter at this
scale. The structural phase checks the single scalar sort, constructors
and grade scope. Generation builds a usage evaluator from the syntax.
Solving includes enumeration, applying the generated evaluator and
comparing with the common goal. The expressions, variable scopes, goal
functions and explicit vectors are fixed research inputs. Inference uses
only the vector length. It saves one annotation per hole, leaving the
linear premise, requested offset count and universal parameters unchanged.

The default stop conditions are 10,000 valuations or one second, checked
before each valuation. The time limit is cooperative. The zero allowance
in `expired` forces the timeout path. The one-valuation cutoff leaves two
candidates unexamined. Neither outcome proves unsatisfiability. The
rejected effect is outside the grammar. The duplicate and discarded
linear input fail regardless of offset grade. In `poly`, setting the hole
to 1 works at every parameter. In `uniform`, the hole must equal the
parameter for every value, which no single choice achieves. Choosing it
after the parameter would reverse this answer.

The status distinguishes structural rejection, a bad suggestion, exhausted
search and incomplete search. It gives no failing source span or minimal
conflict. In particular `invalid` on `wrong` cannot justify rejecting
inference. A user-facing implementation should show expected and actual
counts at the first failing parameter. Author effort here counts annotations
only. There was no timed author trial, no comparison of error recovery by
humans and no measurement of Granule.

For the independent ownership control run
`direnv exec . python3 experiments/graded-ownership/probe.py`. I observed
25 states, 190 transitions and five rejected misuses. In `ownership_controls`
the ledger rejects joining x and u despite their sum of one. Joining x and
y from the same array restores exclusive mutation while the other array
stays shared. This control precedes any decision about numerical grades.

## Reproduce the measurements

Use the [comparison script](../../experiments/graded-ownership/constraints.py)
from the repository root. The public `sample` function assumes the experiment's
natural parameter count, finite tuple syntax and total goals. It checks the
scope of grade references and the explicit vector's bounds. Inference uses
only the length of that vector. The script prints one CSV row per route
and case. The regression suite checks the status and valuation count against
the published data and exercises the existing ledger separately.

```sh
direnv exec . python3 experiments/graded-ownership/constraints.py
direnv exec . python3 -B -m unittest discover -s experiments/graded-ownership -p test_constraints.py
```

The original measurements at `bfdd4932` used the inline experiment without
the additional explicit-vector bounds check. The retained CSV at that
revision is historical. Timings in [the current CSV](../../experiments/graded-ownership/results.csv)
include that check in the structural phase. Compare observations across runs,
allowing wall times to vary.
