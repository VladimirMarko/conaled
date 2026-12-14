# Which computed substitutions preserve rejection?

An author can ask this question once for a substitution on a finite
dependent telescope. The [test](../../../../Examples/NativeBitTest.lean)
looks at each source name and each ordered pair of source names.
It decides preservation for **all** checked queries, with no bound on
the depth of projections or unary words in a future request.

One useful consequence concerns composition. Suppose the first map
preserves every answer and the second map merges two distinct values.
The second map fails the test. Their composite can pass. Test the
composite itself before discarding a useful change of variables.

## An example to try

In the [checked examples](../../../../Examples/NativeBitComputedCases.lean)
start with x : N and a : B(x). Use a destination with y : N and
b : B(s y). Let k be the first projection of (s y, b).

1. Send x to k and a to t y, the declared section at s y. Every
   rejection survives. There is no section competing with a at x in
   the source.
2. Send y to d z and b to t (d z). This turns the rejected equation
   b = t y into a theorem.
3. The composite still preserves all answers from the first context.
   It has one root and no competing payloads there. Membership of a
   in B(s x) remains rejected.

`stable_first`, `unstable` and `stable_composite` check these universal
claims by kernel reduction. `preserved` applies the composite verdict
to sequential substitution on an arbitrary rejected request.

For a positive request take snd (x, a) = a at B(fst (x, a)).
The first image must literally say

```text
snd (k, t y) = t y  at  B(fst (k, t y))
```

Rebuilding the packet from the section alone would use s y in place
of k. Both equations hold. Only the displayed one contains the
requested projections. `literal` compares the form using the existing
[projection laws](../../../../SquareKit/DependentProjectionSubstitution.lean)
and `proof` supplies the derivation at that exact form.

## What the author supplies

Use [`Images.start`, `addRoot`, `add` and `lift`](../../../../Examples/NativeBitBuild.lean)
with [the previous checked terms](../merging.md). Choose a destination,
a key per source root and an item per payload. When extending a
source fiber supply its original key. For `add` also give equality
of the image's normal index with the required normal index. Both
example extensions use reflexivity. The builder generates the typing
derivations and insertion of conversions via
[`TypedSubstitution.extendSource`](../../../../SquareKit/DependentTypedSubstitution.lean).
For decidable destination names `attempt` checks the equality itself.
Its success is equivalent to derivability of the membership request
even in the extended theory. Sending a to t (d y) when x goes to s y
fails this check. There is no valid substitution to test in this case.

`lift` extends both contexts by a payload at the original and
substituted keys. Older images are weakened and the new name is fresh.
In `changed` the new binder depends on the projection of a pair
containing b. `still_different` rules out a proof of equality with b's
image. `closeSlot` then replaces the new value by the same section.
`after_close` and `liftedProof` check the answer and its derivation.

An [image table](../../../../Examples/NativeBitImages.lean) stores a typed
substitution and, at each source name, a checked variable and an image
of the same sort. The variable records identify a root by its word and
a payload by its named origin. Builders generate this inventory.
A bare frame with fitting environments supplies no such coverage.
An author using a custom frame must provide it. A caller with just
a positive proof can still use `Query.specialize` on any typed map.

## Why the test is exact

The [three queries](../../../../Examples/NativeBitQueries.lean) ask for
index equality, membership in a given fiber and equality at a given
fiber. The old decision characterizes both old and extended proofs.
The new action transports the old equation between a raw term and
its normal form. It reconstructs a checked image of the normal side
from the table. [Alignment](../../../../Examples/NativeBitPayload.lean)
uses the transported equation to recover membership at the required
key and inserts the conversion there. The raw side stays exactly as
substituted. `query_form` covers all three requests, including the type.

There is no need to pull a destination coloring back to the source.
The substitution x ↦ s y preserves rejection. When y has color one,
the test value for s y is three. The two possible source root values
are zero and one. `escapes` rules out even a single matching assignment
in this case.

The [separation theorem](../../../../Examples/NativeBitStable.lean)
uses three checks.

1. **Root words.** No image of a distinct root may be a subterm of
   another image, including equality. For x ↦ d z and y ↦ s (d z),
   s x = y changes from false to true. The pair s z and d z passes
   despite sharing a leaf. [Cancel matching outer operations](../../../../Examples/NativeBitWordOverlap.lean)
   until one original word reaches a root. A collision would exhibit
   the forbidden overlap or a word strictly containing itself.
   Conversely any overlap supplies a witness by adding outer operations.
2. **Payload names.** Within each source fiber, distinct payloads
   must retain distinct origins. `twins` merges two of them with no
   section involved.
3. **Declared rival.** At a source word s w the origin of t w is
   also available. Reject a map sending any payload there to a
   declaration. At other words a declaration can first become
   available in the destination, as in the first example.

Word reflection recovers membership at any requested type. It
therefore suffices to check origins within one source fiber. Each
failed origin test changes the answer to an equality request there.
[Positive transport and `verify_rejection`](../../../../Examples/NativeBitCompose.lean)
relate the test to preserving negative answers. `name_case` recovers
the [earlier criterion](../../../../Examples/NativeBitActions.lean)
on a matching name map. `agrees` exercises this for two merged roots.

Why do the finite tests cover all checked records, even records that
the author built directly? [Color every name true](../../../../Examples/NativeBitSupport.lean).
The key's equation and evaluation law force its word's leaf to read
one by cancellation. A payload variable must read at least two.
A declared origin requires a successor word. Otherwise the fallback
expression for the section would force k = 2k + 1. These facts
distinguish the two sorts. [The inventory proof](../../../../Examples/NativeBitInventory.lean)
also recovers the unique fiber of a named payload from membership
across all colors. Conversely every word on an inventoried root has
a checked witness. No induction on the construction history is assumed.

## Assessment and limits

All three independent assessments of the [proposal](brief.md) completed
before acceptance review. They share the same source revision and
mathematical setting. Their agreement is a reason to test the common
assumptions. The Lean proofs above are the evidence for adopting
the bounded interface.

* [Reflection](reflection.md) proposed the overlap and source-fiber
  tests. Its finite comparison covered 903 image assignments.
  The proof removes that experiment's depth and alphabet limits.
* [Typing](typing.md) identified the all-true argument and tested
  reconstruction in Lean. This buys coverage of arbitrary checked
  records over an inventoried source. New declaration families such
  as C and u still need separate analysis.
* [Author experience](author.md) proposed testing the literal
  projection and a stable composite with an unstable factor. Both
  examples are checked. Stability stays a query on a map. Requiring
  it to form the map would lose valid proof transport.

Decidable equality of both name types and a finite enumeration
(`Fintype`) of the source names suffice to run the universal check.
The destination need not be finite. Each overlap check descends
through one word and compares the other at each step. The number
of pairs is quadratic in source names. Word comparisons, computing
the table entries and elaborating the checked terms are additional
costs. The test returns a Boolean. Reporting a failing pair and
producing a concrete rejected request would improve the interface.
There is no parser, arbitrary syntax decision or general extension
admission rule here.

## Replay

In the development shell run
`lake build Examples.NativeBitComputedCases Examples.NativeBitMergeCases`.
The first module checks computed substitutions, the second the
existing name-only examples. The integrated proof audit covers both.
