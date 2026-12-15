# Can authors choose how to recover a handler?

Yes for the [two examples](../../../experiments/expressions/rules/lib.forms).
An author can justify a particular recipe, or run a second algorithm that
turns any request with left and right unit laws into an unrestricted
handler. Both feed the existing compiler. The algorithm itself is ordinary
source. Its generic correctness proof and the final passage from handlers
to typed first-order terms still use Lean.

## From an agreement to preservation

The [previous request](relative/README.md) combines three copies of the
seed, appends a point, tags the result and calls the body. Its equations
are associativity and a right unit. The author proved agreement with a
shorter expression. Installing the result also required a separate
preservation proof in Lean.

The new library takes two predicates on algebras over the original
point and tag profile. A `Relative` handler can require proofs of both
predicates. `RespectsRules` compares its results across homomorphisms
between models satisfying both. It includes the body in the comparison.
A `Fits` witness relates such a handler to one checked without any laws.

`transferFit` uses agreement in the first model, preservation of the
checked handler, then agreement backwards in the second model. This
works for arbitrary predicates of the stated shape. The author can
use it even when some algebras satisfy neither predicate. It requires
an unrestricted representative. Existence of one for every preserved
request does not follow from this proof.

For three copies, `fitThree` uses the earlier agreement and `lawThree`
is a single application of the library theorem. The
[installation](../../../experiments/expressions/rules/Transfer.lean)
uses the author proof with the previous recovery algorithm. That
algorithm associates to the left. The selected recipe `threeC`
associates to the right. The terms differ, and the two routes implement
the same request on the specified models.

The second request combines (empty followed by seed) with (seed
followed by empty), then tags and calls the body. It assumes both
unit laws. Associativity is unnecessary. The author supplies one new
predicate, a request, a recipe and an agreement using both laws.
`lawTwo` applies the same transfer again. The nested program reads both
bindings. It produces two copies of y followed by blue, then two copies
of x followed by blue, preserving every saved word.

## A second recovery algorithm

The two unit laws suggest a construction that works even if the
original point fails both laws.

1. Adjoin a fresh element to the carrier with `PlusOne`. Combine two old
   elements by the given binary operation. Treat the fresh element as
   a two-sided unit. Install this fresh element as the point.
2. Restore a result by sending the fresh element to the original point.
   To lift the tag or body, restore the argument first, then apply the
   original operation and inject its result as an old element.
3. Run the restricted handler in this new algebra on the injected seed,
   then restore its answer.

This is `derive`. The source constructs the algebra and proves both
unit laws. The [generic proof](../../../experiments/expressions/rules/Derive.lean)
establishes two distinct facts for any preserved handler.

* A homomorphism between arbitrary original algebras lifts by taking fresh
  to fresh. It commutes with restoration because it preserves the point.
  Thus the derived handler preserves all such homomorphisms. Existing
  first-order recovery now applies.
* When the original point already acts as a two-sided unit, restoration
  itself preserves the operations. Hence the computed answer agrees with
  the request. Agreement is only required on these models.

`run_derived` transfers the result through the scoped language and stack
for arbitrary source terms and saved tails. For the second request
the recovered syntax is definitionally equal to the hand-selected
recipe. This agreement can hide a real choice of algorithm. Expose the
request, law evidence, recovery function and resulting syntax separately
when the author needs to reproduce that choice. The algorithm still
accepts the full profile. A [partial provider](partial.md) may instead
use evidence about the recovered syntax to drop the unused point.

## Where the host still matters

A point operation expects a function from the empty index type to a
small carrier. The original `noCases` accepts families of types in
`Type 1`. It works for the earlier family of checked handlers, but
the [small application](../../../experiments/expressions/rules/large.forms)
fails type checking. Supplying the point separately, as in the
original request, moves the obligation to connect that value to the
operation into the caller.

The [library](../../../Examples/ExpressionLibrary.lean) exports a
universe-polymorphic eliminator and one small specialization.
Lean checks [both levels](../../../experiments/expressions/rules/levels.forms)
of the general operation. The current independent source reader cannot
reconstruct the inferred level at each occurrence. Use the small
specialization in `emptyAt` and keep the original large application.
A third export provides propositional case analysis for `PlusOne`.
These are library additions. The translator and its syntax are unchanged.

The reader matches 202 entries with explicit names for both unit proofs.
Inlining the left proof in `derive` type checks, but the installed body
refers to a generated auxiliary theorem. The simple comparison rejects
that body. See also [evidence after elaboration](reuse/elab.md).
The [selection check](../../../experiments/expressions/rules/Choice.lean)
examines three specific host applications. Replacing the author proof by
the previous host proof or replacing the selected recipe by its exact
value passes Lean and fails the comparison. These checks do not certify
the history of elaboration or the transitive import closure.

## Replay

Run `bash experiments/expressions/rules/replay.sh` from the repository
root. The script checks the combined project, both universe uses, the
nested implementation and the rejection cases. It prints the evidence
directory. This is a developer replay. Counts describe the obligations
in this project and provide no estimate of independent author time.
