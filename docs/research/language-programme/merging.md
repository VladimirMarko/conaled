# When a substitution turns rejection into a proof

Start with an index x, a payload a at s(x), another index y, and
a payload b whose type mentions a.

```text
x : N
a : B(s x)
y : N
b : B(fst (s x, a))
```

The pair computes by projection, so b is also at s(x). Even the
extension with bits and branches cannot prove a = b at this type.
What happens when we identify b with a, then y with x?

| Request | Original | b ↦ a | Both substitutions |
|---|---|---|---|
| a = b at B(fst (s x, a)) | No | Yes | Yes |
| b at B(s y) | No | No | Yes |
| snd (fst (s x, a), b) = b at B(fst (s x, a)) | Yes | Yes | Yes |

The [checked example](../../../Examples/NativeBitMergeCases.lean)
makes both substitutions with typed components. Sending b to a
requires a conversion along the first projection equation.
The third request keeps the projections in the actual judgment.
The substitution theorem takes the positive derivation to its new
context. A derivation that could be transported in the opposite
direction would contradict the first two rows.

## Which inputs can vary?

The [single-root experiment](colors.md) separated unary index words
with many roots by varying each root between 0 and 1. It did not say
how to realize those tests with later dependent variables. In
particular assigning 1 directly to b can violate membership.

A [frame](../../../Examples/NativeBitFrames.lean) gives one fitting
environment per assignment of Boolean colors to variable names.
Starting from the empty context, add either a new root with value
0 or 1, or [a fiber](../../../Examples/NativeBitKeys.lean) at a checked
index. If that index evaluates to k in the current environment, assign
the payload 2k or 2k+1. Either value satisfies the type. The quotient
by two reads the index and the remainder reads the chosen color.
`Binder.extends_colors` preserves the earlier environment exactly.
Apply it again at every later binder. Payload *values* depend on the
earlier choices, but their colors remain independent. This includes
an index computed from a packet using an earlier open payload.

A [key](../../../Examples/NativeBitKeys.lean) records the original
expression, a unary word over the roots, typing of both, their old
equation and the value in every test. An [item](../../../Examples/NativeBitItems.lean)
also identifies the payload's origin, either a variable or the
declaration t. The latter has color zero and index s(w), so the index
determines its argument w. Its origin stays distinct from a variable
that can be given color one. Both this construction and the earlier
one use [PairAt](../../../Examples/NativeBitPairAt.lean) for open
projection rules. The new second projection retains the computed
index in its type.

## What the author provides

Use `empty`, `root`, `Key.fresh`, `Key.step`, `Key.double`, `Key.fiber`,
`Item.fresh`, `Item.chosen`, `Item.project` and `Item.unpack`.
Use `map` with the binder's `older` action to keep an earlier input.
These constructors supply formation, normalization and evaluation.
The author chooses the terms and the requested type. An arbitrary
new binder, key or item built outside this vocabulary must supply its
record's evidence. Defining a merge also needs a typed component and
compatibility with the chosen environments. This is a Lean interface
for building checked requests. It does not parse arbitrary old terms
or infer their derivations.

The [three tests](../../../Examples/NativeBitQueries.lean) compare
words for index equality and membership. For payload equality at a
given index, both words must agree with the requested word and both
origins must agree. Name equality is decidable. A passing test yields
an old proof by converting both reductions to the actual requested
type. Conversely, a new proof gives validity for every fitting test
environment through agreement on the old signature. Quotients recover
equality of words by separation across the tests. Remainders recover
equality of origins. The argument only inspects the old conclusion.
Intermediate judgments can use the entire extension.

## Exactly when all answers survive

A [name substitution](../../../Examples/NativeBitMerges.lean) assigns
a variable to each source name. It must be typed, and restricting each
destination test along the substitution must give the source test at
the restricted colors. Multiple source names may have the same image.
In that case some source colorings can become inaccessible.

[Query.stable_iff](../../../Examples/NativeBitActions.lean) proves
that all answers survive precisely when both conditions hold. This
is a characterization quantified over witnesses. Only the individual
request check is executable here.

1. Equal images of witnessed index words imply equal original words.
2. Within one normal fiber, equal images of witnessed payload origins
   imply equal original origins.

Index equality and equality at the first payload's type test the two
requirements directly. Together they also cover membership at any
supplied index. Injective renaming suffices, so adding an unused binder
preserves rejection. `Action.lift` instead carries a merge under a
changing binder. For c at B(s y), replacing y by x makes membership
at B(s x) true. Equality with t(x) still fails. The new c remains
independent. Identity and composition preserve the stated forms, and
checking after composition gives the same answer as checking after
sequential renaming. No equality of proof trees is needed.

`Query.specialize` transports a positive old proof along **any**
typed substitution. The exact test for preserving negative answers
above concerns name substitutions. A substitution sending a variable
to a computed term would need a new action on normal forms.

## Replay

Run `lake build Examples.NativeBitMergeCases Examples.NativeBitMixed`
in the project shell. This checks the new examples and the earlier
branch derivation using the shared projection laws.
