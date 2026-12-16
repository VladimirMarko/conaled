# Which functions can a binder inspect?

The [four readings](README.md#where-composition-belongs) give a
problem for automatic proof search. Checking the local law on every
related pair of functions would rule out a valid interpretation.
Here is an exact test for that syntax, including *any* interpretation
of the inspection operation. The syntax has a family of unary changes
indexed by I and one binder introducing one variable in its only
child. For a single change use Unit. The [two syntax maps](../../../../Examples/UnaryReadings.lean)
preserve open evaluation in both directions between that case and
the original four-reading signature.

## Use a finite certificate

Take a pair of models and a relation R on their carriers. Start
with a list of pairs of endomorphisms. The [verifier](../../../../Examples/UnaryCertificate.lean)
requires the identity pair and checks each row (f,g).

1. On every related input pair, the two outputs are related.
2. Feeding f and g to their respective inspections gives related results.
3. For every symbol, composing both sides on the left with its
   two interpretations gives a listed pair. So does composing with the unary map that
   inspects a constant function with the given value.

On the left use four readings, inspection of two grades and a swap
of 0 and 1. On the right use the alarm bit, sampling at zero and
identity change. Relate a reading to its alarm. Two rows suffice,
(identity, identity) and (swap, identity). `decide +kernel` checks
the certificate. Delete the second row and the certificate fails.
Here the only problem is closure. The first row passes both
observation tests.

For k rows and r change symbols, check k pairs of inspections, at most k times the
product of the carrier sizes in input tests, and at most (r + 1)k + 1
membership queries. Each query can scan k rows. Function equality
can inspect the entire domain and inspection itself can be expensive.
These bounds count logical tests, excluding evaluation of the
supplied functions, Lean elaboration and representation costs.

[Reachable search](frontier.md) finds this certificate directly.
The verifier now traverses the supplied list explicitly. The previous
bounded quantifier could enumerate the ambient function space before
filtering by list membership. The logical obligations are unchanged.

## Why the test is exact

A term has just one leaf. Follow it outwards, recording each change
with symbol i as `some i` and each binder that ignores its new
variable as `none`. Prepend each letter. Each acts on a single
value. A binder
that captures the leaf inspects the function described by the word
so far. After that, every outer binder ignores its variable.
Consequently the [compiled line](../../../../Examples/UnaryBody.lean)
has one outer word and either a free variable or one inspected
inner word. A binder between the leaf and its capturing binder can
itself ignore a variable. Such binders belong in the inner word.

The [characterization](../../../../Examples/UnaryTransfer.lean)
allows infinite carriers and symbol sets. All open terms preserve R exactly
when every word passes the first two tests. For sufficiency, apply
the outer word to related assignments or to the related results of
the inner inspection. Conversely the word acting on a free variable
tests arbitrary related inputs. Putting the same word under a
capturing binder tests inspection in the empty context.

For finite symbol sets and finite carriers with decidable carrier
equality and decidable R,
[generate](../../../../Examples/UnaryTable.lean) the least set of
rows from identity with all actions in test 3. Its members
are exactly the word interpretations. Hence the verifier always
has a successful certificate when transfer holds, and the generated
table decides transfer. Larger certificates can include unreachable
rows, so rejection of an arbitrary certificate cannot refute transfer.

## Recover a counterexample

[Failure](../../../../Examples/UnaryFailure.lean) contains a context,
two related assignments, an actual scoped term and a proof of
disagreement. The constructor takes explicit complete enumerations
of both carriers, the letters and the pairs of functions. It finds a bad row in
the generated table and asks the [finite explanation library](../../../../SquareKit/FiniteExplanation.lean)
for a derivation. Reading its unary nodes yields a word. A failed
inspection gives a closed test. Otherwise search the product of the
carrier lists for related inputs separated by this word. One free
variable suffices. The order of enumeration can affect the answer.

For sizes m and n the ambient space contains m^m n^n pairs. The
closure starts at identity and stops at equality or after at most
the ambient size minus one expansions. The reference algorithm
can pay for the ambient space in computing the size bound and
constructing the explicit enumeration. In the [readings example](../../../../Examples/UnaryReadings.lean)
there are 1,024 possible pairs. Identity, swap, the change from
1 to 2 and the cycle on the first three readings generate 1, 2, 2
and 3 pairs respectively with the original inspections.

Build the examples and replay these computations in the development
shell from the project root.

```sh
lake build Examples.UnaryDepth Examples.UnaryCertificate Examples.UnaryBranch
for module in Readings Counterexample Depth; do
  lake env lean -j1 -EhasSorry "Examples/Unary$module.lean"
done
```

* The first three decisions are true, true and false. Each has a
  separate proof via agreement on open terms.
* [The changed reading](../../../../Examples/UnaryCounterexample.lean)
  fails on inspection of one change. The display shows the outer
  word, optional inner word and the two alarm bits, 1 and 0.
* [Changing the inspection too](../../../../Examples/UnaryDepth.lean)
  makes the cycle a useful depth test. The new inspection trips
  when the body maps 0 to 2 and 1 to 0. Every word of length below
  two passes. Two changes trip the alarm, even though every word
  preserves the relation on ordinary inputs. Returning to the old
  inspection and changing 2 to 3 instead gives a free-variable
  counterexample. Its display omits the assignments stored in the
  failure object.
* Finally the two symbols false and true swap 0 with 1 and 1 with 2
  respectively on the left. Both act by identity on the right.
  Each swap alone passes with a two-row certificate. The mixed
  word `[some true, some false]` applies the first swap and then the
  second. It takes 0 to 2 and 1 to 0, triggering the new inspection.
  The last run exhibits that closed failure. Checking the symbols
  separately would have missed it.

The printed runs use Lean's evaluator. The proofs of soundness,
completeness and witness construction do not depend on these runs.
The [binary control](../../../../Examples/UnaryBranch.lean) shows
the limit of testing a single variable. Every tree on one variable
agrees for Boolean conjunction and disjunction, by idempotence.
On distinct leaves assigned opposite values they disagree already
at one node. A procedure for branching syntax must also account
for independently chosen inputs.
