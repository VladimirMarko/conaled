# Bounded until in weak arithmetic

For every RCA₀ model, compactness for sequences of these monitors is
equivalent to weak König’s lemma. The result includes arbitrary Boolean
atoms, negation, conjunction, next and bounded until. The bound can be a
nonstandard number of the model. The [fixed-width implication](../../../experiments/monitor-rca/RichReversal.lean)
still holds in RCA₀ alone. In the computable model some unbounded
sequence has passing finite windows but no computable common trace.

These are checked statements **about models**. [The simple fragment](subsystem.md)
explains the underlying tree argument, the use of internal function graphs
and its [restricted derivability result](restricted.md). The richer language
here still needs a closed sentence comparison and a transfer proof.
[#997](https://github.com/VladimirMarko/conaled/issues/997) tracks both.

## Replay

Use the [pinned revmat environment and driver](subsystem.md#replay).
The driver compiles the original fragment, both new computations and
the comparison against the unchanged host monitors. In the standalone
proof audit look for `Until`, `RichCodes`, `Direct`, `RichReversal` and
`RichBridge`. No change to the main Lean toolchain is required.

## Two ways to read a code

A [code](../../../experiments/monitor-rca/RichCodes.lean) pairs a tag
with a payload. Pairing and projection are those of the underlying
arithmetic model. Every number has an interpretation.

| Tag | Payload | Interpretation |
| --- | --- | --- |
| 0 | old formula code | use the simple fragment |
| 1 | pair of table entries | choose the first on false, the second on true |
| 2 or 3 | child | negate or advance one step |
| 4 | pair of children | conjunction |
| any other | bound and a pair of children | bounded until |

The encoder uses tag 5 for until and 0 or 1 for table entries.
Only 1 means true. Other representations can have the same behavior.
For a nonzero tag each child is strictly smaller than its parent.
`Layer.atCode` describes a traversal. `internal` produces its function
graph given a proof that the history step is definable. This serves both
lowering to simple formulas and a separate calculation of the horizon.

[Expansion](../../../experiments/monitor-rca/Until.lean) uses two rules.
Write L for the waiting operand and R for the goal.

* At zero use `(L or not L) and R`. The tautology keeps the declared
  horizon of L even though the answer depends only on R.
* At n+1 use `R or (L and next U(n))`. Express disjunction by negation
  and conjunction.

Parameterized recursion supplies the whole expansion function in the
model. Its horizon is n plus the maximum of the two child horizons.
If the expanded children have a and b nodes, `expansion_size` proves
that the expanded tree has **a + (n+1)(a+b+6)** nodes. The proof counts
repeated occurrences and includes the tautology. Nesting expansions
can multiply the cost. This count gives no bound on the size of the
number coding that tree or on the run time of graph construction.

The [direct evaluator](../../../experiments/monitor-rca/Direct.lean)
keeps the original operand indices. It looks for a delay d at most n
where R succeeds and tests L at every earlier offset strictly below d.
It never constructs n copies of the operand syntax. The check can visit
the same read cell many times. A single evaluation graph supplies the
answers for all these references.

To construct the graph by history recursion, address each read by its
formula code, word and **remaining** length. Increasing an offset weakly
decreases that length. Moving to a child strictly decreases the formula
coordinate. Thus every lookup refers to an earlier address. Graph
formation uses bounded conditions and existing functions of the model.
The graph contains no external search over traces.

## Agreement and the strength of the result

The expansion proof uses Π⁰₁ induction on n to compare all start
positions with the direct waiting condition. The comparison for a
whole formula uses Π⁰₁ strong induction on its code. Both evaluators
use the same underlying simple read convention, so `agree` compares
their cells even off the usable window. An off-window read does not
license a verdict. The independently calculated horizon agrees with
the expanded horizon by internal strong induction.

For any internal sequence, composing it with the lowering function
gives an internal sequence of simple codes. The proofs transfer both
the finite-window condition and the common-trace condition for each
fixed trace. In the opposite direction tag zero embeds every old code.
Neither direction forms the range set of a sequence. The
[reversal and counterexample](../../../experiments/monitor-rca/RichReversal.lean)
now follow from the simple reversal and bounded case.

[The full-model comparison](../../../experiments/monitor-rca/RichBridge.lean)
encodes each original formula, using both values of any Boolean predicate.
It proves the same structural horizon, agreement with satisfaction at
each fitting offset and the original pending or conclusive verdict
from index zero. `full_iff` compares the compactness statements via
the original simple-fragment result and the host path equivalence.

## What the endpoints test

Wait at most two steps while the bit is true for a false bit followed
by a true bit. The goal's next operation requires four observations.

| Input | Verdict | Reason |
| --- | --- | --- |
| 110 | pending | The fourth bit is missing |
| 1101 | satisfied | The first goal occurs at 2, where the waiting bit is already false |
| 1001 | violated | The waiting bit also failed at 1 |

`last_chance` and `earlier_failure` check the direct coded answers for
any agreeing word of length four. A constant atom still requires the
current observation. At bound zero even a vacuous waiting condition can
increase the declared horizon if it contains next. Unbounded eventuality
is outside these claims.
