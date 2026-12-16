# Finding open equation proofs

Use the original [nine rules](../../../SquareKit/FirstOrderEquations.lean)
when the author wants a specific derivation. With explicit effective
presentations we can find a proof whenever one exists. We can also ask
which axiom occurrences the procedure chose. This study leaves the
[Cartesian completion](projects/derivation.md) separate. Semantic
agreement alone need not give a tree in these nine rules.

## What makes positive search complete?

[Search](../../../experiments/expressions/enumerate/Search.lean)
works for any finitary rules with small judgments and labels. It needs
decidable equality of judgments and a function giving a finite list of
labels at each stage. A label can include arbitrarily large terms. Fairness
requires that each label occur at every sufficiently late stage. No
comparison of labels is required.

At stage `n`, start with an empty table and run `n` rounds on that
stage's list. A round tests every label against the preceding table and
appends every successful rule with its premise proofs. Read the first
entry for the requested judgment. Within one stage this prefers smaller
height, then earlier labels. Each premise uses the same policy. Duplicate
entries stay in the table. Across successive stages a newly admitted label
can change the choice.

For any given derivation, induction gives a threshold for each child.
Finitely many thresholds have a common bound. Allow another round for
the parent and wait until its label is present too. This proves
`Rules.succeeds_iff` for closed proof trees, even when the judgments
themselves have free variables. Success supplies an actual tree. The
converse guarantees a hit eventually and need not return the original
tree. A caller can try increasing stages indefinitely. No terminating
decision procedure for failure follows.

[Code](../../../experiments/expressions/enumerate/Code.lean) compares
open terms at fixed context and type. It keeps de Bruijn indices, the
hidden projection and binding types, and both indices of a primitive.
Injectivity justifies equality tests. [Supply](../../../experiments/expressions/enumerate/Supply.lean)
enumerates types, contexts and typed terms by increasing depth. It builds
each simultaneous substitution one variable at a time using terms in
the destination context. The caller supplies eventually covering finite
lists of operations per input and output type and of axiom indices, plus
decidable equality in each operation family. Finite lists repeated at
every stage suffice for finite families.

[Labels](../../../experiments/expressions/enumerate/Labels.lean)
enumerates every rule instance, including substitutions and bodies under
a fresh variable. `findProof_iff` checks with `propext` and `Quot.sound`.
There is no appeal to a uniform selector for arbitrary presentations.
The full enumeration grows very quickly. The runs below choose small
finite lists directly and do not establish practical performance of
the complete schedule.

## A binder and two identical laws

An independent setter supplied this task after the procedure and
the two handler searches were fixed. The later `Charge` import and
three extra `#eval` commands per handler only measure the searches.
After review I also replaced the local substitution constructors and
uniqueness proofs with [the shared ones](../../../SquareKit/FirstOrderContext.lean).
The finite lists and their order are unchanged.
With one free ground variable
`x`, take two labels `left` and `copy` for `f(x) = h(g(x), f(x))`
and one label `right` for `g(x) = h(g(x), f(x))`. Derive
`(let y = x in f(y)) = g(x)`.

[Peak](../../../experiments/expressions/enumerate/Peak.lean) uses Bool
operations indexed by source and result type. The binary call takes
a pair. [Local reduction](../../../SquareKit/FirstOrderReduction.lean)
contracts the let and stops at distinct terms. Orienting these axioms
toward smaller sides cannot rewrite either of those terms. The manual
proof and the search both go through the larger common right side.

The theorem `eventually_found` supplies all three axiom names and both
Booleans at every type pair and stage. Applying `findProof_iff` to the
manual proof gives eventual success of the full schedule. We use a
restricted pool to measure a concrete run.

The pool lists the two endpoints and distinct axiom sides, four ground
terms in all. Supply the outer beta contraction separately. Scheduling
the three axioms, beta and the generated block gives 184 labels. The
block supplies four reflexivities, 32 projections, 16 symmetries, 64
transitivities and 64 instantiations. There are no supplied terms under
the binder in this pool.

* The third round finds a proof after two rounds miss. The proof uses
  `left, right`. Keeping beta first and swapping the axiom labels
  `left` and `copy` selects `copy, right`.
  Translating each primitive to its opposite Boolean label and replaying
  the axiom images preserves both traces.
* With just the three axioms and the beta step as available rule
  instances, no number of rounds reaches the goal. This is exhaustion
  of a restricted search in a theory with a proof.
* If the theory itself keeps just the left equation, the Boolean model
  interpreting the unary operations as distinct constants and the binary
  operation as constant false refutes the goal. This rules out **every**
  derivation in the reduced theory.

## What did the caller still supply?

[Focus](../../../experiments/expressions/enumerate/Focus.lean) starts
from a list of law indices, generates substitutions from a variable
pool and tries one supplied surrounding body on each compatible result.
[Triple](../../../experiments/expressions/enumerate/SeekTriple.lean)
recovers associativity with three arguments instantiated by the one
available variable, then wraps the result. [Turn](../../../experiments/expressions/enumerate/SeekTurn.lean)
uses the involution law directly under a body. Each selected proof
feeds the same compiled handler exchange as the manual certificate,
for arbitrary inputs, source term and saved stack. The caller still
proves the interpretation laws and writes the body. For these short
proofs the manual route already specifies the relevant law and needs
at most one explicit substitution. Discovery has shifted work into
choosing a pool. Keep it an optional library operation.

[Charge](../../../experiments/expressions/enumerate/Charge.lean)
counts one probe per equation comparison in linear table order.
Charge all premises even for a failed label, so early termination can
cost less. The answer column scans the final table once. The last
column prices a separate reread from that table for every proof edge.

| Query | Labels × rounds | Table sizes before rounds | Premise probes | Answer | Proof nodes | Edge probes |
|---|---:|---|---:|---:|---:|---:|
| Triple | 7 × 3 | 0, 2, 8 | 18 | 15 | 3 | 8 |
| Turn | 4 × 2 | 0, 1 | 3 | 4 | 2 | 1 |
| Binder, original order | 184 × 3 | 0, 40, 126 | 19,162 | 159 | 6 | 184 |

The first two runs each supply one variable, generating one substitution
per law. The binder case generates four substitutions for each of the
16 ordered pairs. Probe prices omit traversal within a comparison,
substitution, allocation, compiler execution and kernel checking. The
accounting pass recomputes earlier tables. Stored children are functions
and a consumer can repeat lookups by forcing them more than once.
These figures describe a logical schedule, without a native speed claim.

Run `bash experiments/expressions/enumerate/replay.sh` in the project
shell from the root. It rebuilds the original comparisons and checks
the new clients in their respective generated projects. The executable
results have separate kernel checks for the selected judgments and
label traces.
