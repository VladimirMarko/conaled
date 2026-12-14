# What the arithmetic checker can rule out

For [#935](https://github.com/VladimirMarko/conaled/issues/935) the
[closed sentence](../../../experiments/monitor-rca/Sentences.lean)
`compact` says that finite satisfiability of a sequence of simple
monitors gives a common trace. **There is no proof of this sentence
in the pinned RCA₀ calculus.** The computable model falsifies it.
`unprovable` applies the [soundness argument](subsystem.md#what-the-checker-accepts)
to this particular syntax. No completeness principle enters that proof.

Two other sentences hold in every RCA₀ model. One equates `compact`
with weak König’s lemma. The other, `fixed`, asserts compactness
given a common strict upper bound on the horizons. Their validity
does not yet give us derivations in that calculus.

## Reading the syntax

Use the same [PA⁻, Σ⁰₁ induction and Δ⁰₁ comprehension](subsystem.md#what-the-checker-accepts)
as before, including both sorts of parameters in the schemes. Keep
the separate bounded comprehension restriction in the logic.
`Form m n` has `m` bound set slots and `n` bound number slots,
numbered from the newest of each sort. Both free parameter types
are empty. All four principles below have type `Form 0 0`.

| Sentence | Interpretation in any RCA₀ model | Checked comparison |
|---|---|---|
| `compact` | For every internal horizon, evaluator and formula sequence, finite windows imply a common trace | `compact_iff` |
| `fixed` | The same implication under a single bound for all rows of the sequence | `fixed_iff`, `fixed_valid` |
| `weak` | Every infinite binary tree in the model has a set path in the model | `weak_iff`, `reversal_valid` |
| `weakFun` | The path is given by an internal function graph | `weakFun_iff`, `function_valid` |

[Arithmetic arguments](../../../experiments/monitor-rca/Graphs.lean)
compile to formulas relating the inputs to one result. Start with
`holds_pairing`. The proof of `Arg.graph_iff` tracks the old slots
under each auxiliary existential, including the slot for the output.
This lets authors compose length, entry, subtraction and pairing
without adding symbols to arithmetic.

[Tables](../../../experiments/monitor-rca/Tables.lean) are sets of
pairs. Total single-valued tables correspond exactly to the functions
whose graphs belong to the model. A pair decodes every number, so
this test leaves no unexamined part of a set. The two outer tables
must satisfy the horizon and read equations. The [earlier existence
proofs](../../../experiments/monitor-rca/Syntax.lean) supply both,
preventing vacuous truth. Every number is a valid simple formula
code by `cases_code`. This includes nonstandard inputs.

[Windows](../../../experiments/monitor-rca/Windows.lean) change the
order of quantification in a crucial way. For each finite initial
group one word must work for all its rows. In the conclusion one
set of bits must work for every row, but each row gets its own
fitting word agreeing with the set. There is no demand for a graph
choosing those words simultaneously. The [tree sentences](../../../experiments/monitor-rca/TreeSentence.lean)
use unbounded **codes** for infinitude and quantify over every length
for the path. The prefix test uses lengths and entries only after
checking the sequence hypotheses.

## From validity to proof

The [pinned calculus](https://github.com/flgrubm/revmat/blob/5e25cc92773cd1e54ceca1b32a0372769a763bfa/ReverseMath/Deduction/Calculus.lean)
uses one-sided second-order LK. A proof records a finite multiset of
axioms, evidence of membership and a derivation with restricted set
instantiations. Provability asserts that this type is inhabited.

`represent` reconstructs the arithmetic operations of a small Tarski
structure whose equality is identity. It preserves the entire set
domain. `counter_iff` uses [faithfulness](https://github.com/flgrubm/revmat/blob/5e25cc92773cd1e54ceca1b32a0372769a763bfa/ReverseMath/Deduction/Faithful.lean)
to identify countermodels of that kind with small RCA₀ countermodels.
The reverse implication also establishes nonempty sets of sets and
the bounded Henkin comprehension needed for soundness.
`counter_compact` constructs such a countermodel for `compact`.

`conditional_targets` makes the missing direction explicit. For
each positive target we would need a countermodel of that kind
from nonprovability, or a direct derivation. First-order completeness
does not handle these set binders. Unrestricted second-order
instantiation exceeds the chosen proof rules. A construction using
equivalence classes of numbers would also have to justify how
membership descends to the quotient. Even proving the countermodel
property would give proof existence through `transfer`, leaving
extraction and effective checking of a particular proof as separate work.

Run the [isolated replay](subsystem.md#replay) to check these files
together with both model experiments. The sentence comparison covers
the simple codes. [Bounded until](until.md) currently has a model
comparison only.
