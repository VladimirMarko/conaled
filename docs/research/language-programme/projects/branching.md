# Search under branching and inspection

Use [`Branching.search`](../../../../Examples/BranchingSearch.lean) to
compare two finite models through a relation. Supply a decidable relation,
decidable carrier equalities, the list of change symbols, the list of
related pairs and the maximum number of nested inspections. The lists
may repeat entries. For a positive verdict prove both lists exhaustive.
See [the alarm client](../../../../Examples/BranchingAlarm.lean) for an
instance and run the following in the repository shell.

```sh
lake build Examples.BranchingSearch
lake env lean -j1 -EhasSorry Examples/BranchingAlarm.lean
```

The first line of results is `[none, none, some (2, 0)]`. The client
executes both projections of the returned scoped term. The second line
counts distinct root rows, `[3, 3, 4]`. Each run starts from scratch.

## Why two budgets can agree before a failure

On 0, 1, 2 mark only 2, comparing each value with its mark on the
two-element chain. Both models use minimum and identity. Right inspection
always returns zero. On the left, inspection returns 2 when a function
maps 1 to 1 and 2 to 0, returns 1 for the triple 011 and otherwise returns
zero. At depths zero and one the reachable root pairs equal the relation.
All three pairs are free inputs and `depth_one` proves preservation through
one inspection. At depth zero the same conclusion also follows directly
because both operations respect the mark.

Now evaluate `inspect x. inspect y. min(x,y)`. For successive x the inner
bodies have tables 000, 011 and 012. Thus the outer body is 010 and the
answer is 2 against 0. The closed witness in `depth_two_fails` rules out
stopping at the first unchanged root set. `selected` proves the term returned
by search itself needs both levels. `uncovered` deduces a gap in the
zero-budget unary table from the cutoff theorem. A second inspector recognizes
011 directly. Every closed term at depth one then passes, yet a free
parameter equal to 1 exposes a failure. See `without_input` and
`needs_input`.

## What the search retains

[Renaming](../../../../Examples/BranchingBody.lean) can merge free
variables assigned the same pair. One variable per related pair suffices
even with no free inputs. Under a binder the new variable instead reads
the first coordinate of a larger world. Old variables retain their
previous meaning. At d enclosing inspections the two worlds have sizes
m^d and n^d for carriers of sizes m and n. They vary independently.
One row records two functions on these worlds **from the same program**.
This preserves the simultaneous answers available to arbitrary inspectors.

[The table](../../../../Examples/BranchingTable.lean) starts from the
variables and, with positive budget, all inspected rows of the larger
world at one less budget. Close under changes and ordered pairs until
no new key appears. These operations allow arbitrarily deep trees between
inspections. `valid` proves evaluation and the budget for each retained
witness. `contains` proves coverage by induction on budget and structural
induction within a level. Consequently `failure` needs no exhaustiveness
hypotheses and `pass_iff` needs both. A missing symbol or input can make
an empty search result inconclusive.

The [work loop](../../../../SquareKit/FiniteSaturation.lean) carries
syntax as payload, retaining the first occurrence per key through
[frontier filtering](../../../../SquareKit/FiniteFrontier.lean). The
[finite closure library](../../../../SquareKit/FiniteGeneration.lean)
instead exposes sets of values with a separate existence theorem for
terms. This client needs executable scoped witnesses at every lower level.
Fuel is one plus the ambient row count m^(m^d) × n^(n^d), calculated
from cardinalities. The last round checks stability. The loop compares
functions extensionally, scanning lists and evaluating closures. At r
retained rows and s supplied symbols a round proposes sr + r² entries
before filtering. Even writing the fuel can become expensive. Witness
construction renames children under zero-binder extensions and may copy
large terms. No minimum size or time guarantee follows. Keep the
[unary search](frontier.md) for shortest unary bodies at unrestricted depth.

## When a finite test settles all depths

`realizes_iff` checks a sufficient premise by membership in the body table
with one fresh variable. Every pair of unary functions respecting the
relation must have a shared representative at budget k. The test may
require enumerating the whole function space. In that case `cutoff`
reduces unrestricted preservation to budget k+1. Probe each representative
under inspection and test ordinary constructors on free variables, then
apply the existing scoped transfer theorem. For Boolean equality with
negation and conjunction the constants, identity and negation suffice
already at k = 0, regardless of either inspector. A failed coverage
premise gives no negative answer. General decidability remains open.
[Issue #1166](https://github.com/VladimirMarko/conaled/issues/1166)
investigates combining witnesses on small groups of simultaneous tests.
