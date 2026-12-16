# Combine small tests under a binder

For finite branching models that share a near-unanimity program,
preservation at **all** inspection depths is decidable. A single
program of arity k+1 must return the repeated value whenever at most
one input differs, in both models. Its own inspection depth q may be
positive. Assume k ≥ 1.

[The decision theorem](../../../../Examples/BranchingBound.lean)
uses the [bounded search](branching.md) with decidable equality on
the finite carriers, a decidable relation and exhaustive lists of
symbols and related pairs. A failure still returns the program on
those pairs. The cutoff is a worst-case mathematical result. For
practical comparisons try the coverage test in the bounded guide first.

## Why the same program matters

Take Boolean meet on the left and join on the right, both with
negation. Define a second binary operation by negating the inputs
and output of the first. Combine the three pairwise results of the
first operation using the second. On the left two true inputs suffice
to make one pair true. On the right two true inputs are needed to hit
all pairs. [The same tree computes majority](../../../../Examples/BranchingVote.lean)
in both. This works for arbitrary inspection operations and any
relation. Two separate programs would leave open which one to execute.

Can the shared program itself need a binder? In `observed`, unary
change is identity and the binary operation is meet. Every term
without inspection has some input whose value false forces the whole
term false. Such a term cannot give a majority of three (`no_zero`).
The inspector negates the value of its body at true. Meet the fresh
variable with an old expression under this binder to negate that
expression. Negating the meet of three negated pairwise meets now
implements majority with two nested levels. This gives a genuine
positive-depth use of `decision` in `decide_observed`. With k = q = 2
the bound is 13,631,488. The proof does not execute that search or
claim that depth two is minimal.

Consider a desired joint output on a nonempty finite family of tests.
If every nonempty subset of size at most k admits a program of depth n
or less, [glue](../../../../SquareKit/LocalAgreement.lean) supplies
one program for all tests. Above k rows, pick k+1 different rows.
Recursively obtain one witness for each way of omitting a chosen row.
At every row at most one witness can be wrong, so combine the witnesses
by substitution into the shared program. For s rows the result fits
n + q max(s−k, 0). [The substitution proof](../../../../Examples/BranchingAgreement.lean)
uses weakening under binders and the existing scoped algebra laws.

## What stabilizes

Record exactly k rows, repeating observations when fewer are needed.
Let C be the product of the two carriers. Each variable gives a column
in C^k. One fact consists of a **set** of available columns and a
target column. Renaming variables in both directions proves that the
set suffices, even for duplicate columns and the empty context.
With r = |C|^k there are 2^r r facts.

The inductive relation `Generated` gives finite derivations. Start at
the available columns and close under pointwise changes and ordered
binary operations. For inspection guess the paired body outputs on
all k |C| extended rows. Each row is copied once per fresh pair, with
the new variable reading that pair. Require derivations for every
restriction to k rows, with repetitions. For the left inspector read
the left output while holding the right input fixed, and conversely.
Each model provides a default by inspecting the identity.

* `generate` derives a fact for any syntax, using its actual body
  outputs under a binder. This direction works without the shared term.
* For the converse, let F(n) contain facts with a depth-n witness,
  allowing shallower terms. Put D = 1 + q k (|C|−1). Among successive
  multiples of D there is some n ≤ 2^r r D with F(n+D) = F(n).
  Otherwise each step would add a fact beyond the finite capacity.
* `sound` puts every derivable fact in F(n). For inspection, take
  the bounded witnesses of the restricted premises, glue at cost
  q k (|C|−1), then bind at cost one. Stability brings the result
  back to F(n). The glued program realizes the entire proposed table,
  so fixing one opposite input for each inspector is sound.

Repeating the root assignment k times proves `joint_cutoff`. Padding
lets us use only the last summand of the bound suggested in
[#1166](https://github.com/VladimirMarko/conaled/issues/1166).
For the Boolean majority example r = 16 and D = 1. The resulting
1,048,576 levels would be prohibitive with the full table algorithm.
The formal decision uses the cutoff. We have no implementation here
that searches derivations directly.

## Why the hypothesis cannot simply be dropped

[The tag family](../../../../Examples/BranchingTags.lean) uses k+1
tags plus true and false against a singleton. Only false is related.
Each unary marker selects every tag except one and rejects both bits.
The inspector fires precisely on the function selecting all tags and
rejecting the bits. The binary operation requires two true inputs.

Any k probes miss a tag. Its marker therefore realizes the desired
answers locally. The theorem `spurious` derives the firing result even
with an empty set of input columns. For positive k, `violates` shows
the bad output at any row. Yet `transfer` proves preservation for
every actual program. With one varying input and any fixed parameters,
all programs are constant, identity, or bit-valued with some tag
missing. Thus no inspector ever fires. This separates the inference
rules from actual programs without a gluing guarantee. The carriers
grow with k and general decidability remains open.
