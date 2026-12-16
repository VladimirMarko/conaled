# Find a shortest failing unary body

For a new [unary model](unary.md), call
[`UnaryBody.Sparse.search`](../../../../Examples/UnarySparse.lean)
with an ordered enumeration of letters, including the binder. The small
swap example discovers its two-row invariant in four transitions.
A failed check of a proposed singleton certificate for this example
only signals that a row is missing.

Run from the repository shell.

```sh
lake build Examples.UnaryOrbit
lake env lean -j1 -EhasSorry Examples/UnaryOrbit.lean
lake env lean -j1 -EhasSorry Examples/UnaryDepth.lean
```

The last command retains the exhaustive reference. In the new trial
`Sum.inl (k, true)` reports the number of reachable rows and the result
of an independent certificate check. A right result contains the outer
word, optional body of a capturing binder and two unequal alarm bits.

## Why the returned word suffices

[The frontier](../../../../SquareKit/FiniteFrontier.lean) starts with the
identity pair. Inspect a whole depth in discovery order until the first
bad row. If all pass, visit parents in that order, then letters in
enumeration order for each parent. Prepend the letter to its parent's
explanation. Keep the first occurrence of each new row, comparing the
functions pointwise. Repeated letters are allowed. This orders the
explanation from the leaf out, so the last letter added appears first
in the printed word.

The invariant in `Level` covers every word through the current depth.
All shorter words already lead to tested rows. Every new row has an
explanation at the current depth. Equal pairs have the same successors.
So discarding a later visit cannot lose a shorter counterexample.
The pair of interpretations determines both the test on related inputs
and the test under a capturing binder.

* On rejection, `minimum` proves failure and validity of **all** shorter
  words. [The witness construction](../../../../Examples/UnaryFailure.lean)
  shared with the reference prefers a closed probe when that test fails.
  Otherwise it chooses related inputs and returns the open term over
  one variable. The proof measures body length. Adding a capturing
  binder can make the closed term longer than another failing term.
* On exhaustion, `invariant` identifies the result by membership with
  the original finite closure for a finite signature. `accepted` proves
  that the [independent verifier](../../../../Examples/UnaryCertificate.lean)
  accepts that result. `agreement` gives equality of the decisions.
  The equalities to the reference and the cardinality reasoning are
  proofs. The executable needs neither reference table nor enumeration
  of endomorphisms.

With carrier sizes m and n the loop gets fuel m^m · n^n, computed
from those two numbers. Each nonempty successful level strictly
increases the number of distinct tested rows. At fuel zero every
possible row must already have been visited. This argument needs
`scan_ok`'s lower bound on fuel. Calling the work loop with a smaller
budget could return an incomplete candidate. Use `search` for a decision.
A large capacity still takes space for the integer itself.

## What ran

[UnaryOrbit](../../../../Examples/UnaryOrbit.lean) checks the earlier
identity, swap, changed inspection inputs, three-cycle, depth-two alarm,
open failure and separate and mixed swaps. The mixed case reaches five
rows and tests four before returning the body [true, false]. Two simultaneous
one-letter failures exercise the tie policy. Trying false first selects
a closed probe. Trying true twice before false selects an open word.
The two kernel proofs check the actual selected words.

For the large case, rotate a finite cycle and compare with a two-cycle
through parity. Both inspectors sample at zero. On any even cycle
`even` proves transfer directly because taking the remainder modulo the
cycle size preserves parity. The finite test also rejects size three.
For size 64 it returns 64 rows in a space of 4 · 64^64 pairs.

The [casebook](../../dependent-elaboration-cases.md) explains a hidden
cost in the previous checker. I stopped the large certificate run when
memory grew. Printing the elaborated checker showed an implicit
enumeration of all pairs of functions. Explicit list traversal restored
the intended algorithm. The regression check in UnarySparse rejects
a direct reference to the old function-space enumeration in the named
definitions it inspects. This check is specific to the current declaration
names. It does not check arbitrary supplied model functions or the full
transitive closure.

## Work and retained explanations

These are counts under a source list model. `profile` replays level
expansion and first failure. It charges one membership lookup per
candidate transition and one comparison per row visited by the lookup.
A new row goes to the front of the temporary membership list. The
next level instead starts with all previous levels in discovery order.
`replayCost` counts the identity query and both successor queries per
row on a valid Unit signature certificate. The counters exclude their
own instrumentation. They are observations of the specified traversals,
without a machine cost theorem.

| Case | Reached | Tested | Transitions | Row comparisons | Sum of word lengths |
| --- | ---: | ---: | ---: | ---: | ---: |
| Swap | 2 | 2 | 4 | 5 | 1 |
| Depth two | 3 | 3 | 4 | 6 | 3 |
| Mixed swaps | 5 | 4 | 9 | 21 | 6 |
| Rotation 64 | 64 | 64 | 128 | 4097 | 2016 |
| Rotation 64 with repeated change | 64 | 64 | 192 | 4161 | 2016 |

For an even rotation of size k, the frontier contains a single word
at each depth 0 through k−1. The binder reproduces each current row
and the rotation returns to the identity after k steps. Lookup visits
1 through k for the binder and 1 through k−1 then 1 for rotation.
The repeated change costs one further comparison per row. Independent
certificate replay at k = 64 uses 129 membership queries and 4161 row
comparisons. List search remains quadratic on this family. The direct
parity proof uses no search.

Each row comparison can request up to m+n pairs of function values.
Each tested row can require mn input tests and one pair of inspections.
At size 64 a full logical pass checks 8192 input pairs, 4096 related,
and 128 inspections sampling at zero. Computing a function value can
walk a whole chain of composed functions. Each rotation acts by successor
and remainder, while a binder letter inspects a constant function.
The swap model compares two grades in one inspector and samples the
other. Arbitrary inspectors can do more work. Recovering a witness
also retests the probe and in the open case can enumerate all mn
input pairs with duplicate-free lists. With repetitions use the product
of the two list lengths. That work is separate from the table above.

Only keys survive in the completed levels. The frontier keeps one word
per row, with a predecessor as its tail. The last column charges all
admitted words in full over the run. At depth d with f frontier rows
and r letters, the expanded list can additionally hold rf words of
length d+1. On the 64-cycle with a duplicate letter, at most one
frontier word of length 63 and three candidate words of length 64
are needed together under this representation. This excludes recursion
frames, the key functions and copied table spines. It gives no physical
sharing guarantee. The final certificate needs only the keys.
