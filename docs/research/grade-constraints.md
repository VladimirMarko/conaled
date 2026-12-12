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
other processes active. Run the block below in the project environment.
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

From the repository root at the toolchain of `ba677efc`, run the following.
The CSV records the first measured status and valuation count alongside the
medians. Times vary. This is a measurement script for the literal inputs
shown here. It assumes in-range explicit annotations and total goals and
offers no public solver or input parser.

```sh
direnv exec . python3 - <<'PY'
from itertools import product
from statistics import median
from time import perf_counter_ns as clock

# Straight-line terms. A tuple is (operator, left, right).
# Integer indices 0..e-1 are holes, e..e+a-1 are universal.
def shape(t, width):
    match t:
        case 'x' | 'u' | '0':
            return True
        case ('+', s, r):
            return shape(s, width) and shape(r, width)
        case ('*', int(i), s):
            return 0 <= i < width and shape(s, width)
        case _:
            return False

def counts(t):
    match t:
        case 'x': return lambda v: (1,0)
        case 'u': return lambda v: (0,1)
        case '0': return lambda v: (0,0)
        case ('+', s, r):
            f, g = counts(s), counts(r)
            def pair(v):
                x, u = f(v)
                y, w = g(v)
                return x+y, u+w
            return pair
        case ('*', i, s):
            f = counts(s)
            def scale(v):
                x, u = f(v)
                return v[i]*x, v[i]*u
            return scale

def sample(t, witness, a, goal, infer, budget=10000, limit=10**9):
    e = len(witness)
    start = clock()
    if not shape(t, e+a):
        return ('rejected', 0, clock()-start, 0, 0)
    typed = clock()
    use = counts(t)
    generated = clock()
    def result(status):
        return status, n, typed-start, generated-typed, clock()-generated
    n = 0
    candidates = product(range(3), repeat=e) if infer else [witness]
    for h in candidates:
        for p in product(range(3), repeat=a):
            if clock()-generated >= limit:
                return result('timeout')
            if n >= budget:
                return result('unknown')
            n += 1
            if use(h+p) != (1, goal(p)):
                break
        else:
            return result('sat' if infer else 'valid')
    return result('unsat' if infer else 'invalid')

zero = lambda p: 0
twice = lambda p: 2
update = ('+', 'x', ('*', 0, 'u'))
cases = [
    ('unused', ('+', 'x', '0'), (), 0, zero),
    ('discard', '0', (), 0, zero),
    ('duplicate', ('+', 'x', 'x'), (), 0, zero),
    ('double', update, (2,), 0, twice),
    ('wrong', update, (1,), 0, twice),
    ('nested', ('+', 'x', ('*', 0, ('*', 1, 'u'))), (2,2), 0, lambda p: 4),
    ('poly', ('+', 'x', ('*', 1, ('*', 0, 'u'))), (1,), 1, lambda p: p[0]),
    ('uniform', update, (0,), 1, lambda p: p[0]),
    ('effect', ('write', 'x', 'u'), (), 0, zero),
    ('cutoff', update, (2,), 0, twice, 1),
    ('expired', update, (2,), 0, twice, 10000, 0)]
t = 'x'
for i in range(9):
    t = ('+', t, ('*', i, 'u'))
    n = i+1
    if n in (2,4,6,8,9):
        cases.append((f'sum{n}', t, (2,)*n, 0, lambda p,n=n: 2*n))
print('case,route,status,valuations,typing_ns,generation_ns,solving_ns')
for name, expr, h, a, goal, *limits in cases:
    for infer in (False, True):
        rows = [sample(expr,h,a,goal,infer,*limits) for _ in range(12)]
        status, n, *times = zip(*rows[1:])
        print(name, 'infer' if infer else 'explicit', status[0], n[0],
              *map(median,times), sep=',')
PY
```
