# Distinguishing independent payloads at one index

At the index s(x), the author can use the declaration t(x) or a
separate input y of exactly the same type. Can the extended branch
theory prove that y equals t(x)? The [earlier singleton model](reflection.md)
makes this equation true for every assignment. Yet the packet
interpretation refutes it. What test can actually recover an old proof?

## Keep the index and vary the payload

Start with one variable x of type N. Allow any number of further
variables, each in B at an index computed from x. Use the existing
[normalizations](../../../Examples/NativeBitNormalForms.lean) for those
indices. They retain the actual expressions, including projections.
The old unary symbols have no arithmetic equations. As before we can
encode x by zero and s and d by appending distinct digits, using
2n + 1 and 2n + 2.

The [new interpretation](../../../Examples/NativeBitColors.lean)
admits exactly 2k and 2k + 1 in B(k). The quotient by two recovers the
index. The remainder is a color. Give t the even member at its required
index. The two new choice rows can use the two different colors.
This interpretation validates the **whole** extended table.

A [slot](../../../Examples/NativeBitSlots.lean) retains its own name,
type and color when later variables are added. For any pair of distinct
names assign true to just one. To distinguish an input from the
declaration, assign true to the input. Thus two colors suffice even
when many variables share an index. We never need an assignment with
all values distinct.

## What the decision covers

A [payload](../../../Examples/NativeBitLayer.lean) starts with a slot
or t at a computed argument. A layer packs its index and the payload,
then projects the second field. Repeat as desired. The target index
can be another computed expression or a first projection of such a
pair, even one containing an independent input.

| Exact requested judgment | Successful comparison |
|---|---|
| p belongs to B(z) | The reduced index of p equals that of z. |
| p equals q at B(z) | Both indices match z and both payloads come from the same slot or both come from t. |

The [necessity proof](../../../Examples/NativeBitCompare.lean)
interprets any new closed derivation at the assignments above. A
closed derivation can still have variables in its telescope. Agreement
on the inclusion lets us read its old conclusion in the two-color
model. Taking quotients checks membership. Comparing the remainders
across assignments determines the origin.

In the other direction [Query.certify](../../../Examples/NativeBitRecover.lean)
converts the two reductions to the actual requested fiber and joins
them through their common normal form. For a declaration value the
predecessor of its successor index determines the argument of t. The
fallback in `normal` on other words is unused by this constructor.
`Query.recover` obtains the successful comparison from the supplied
new proof. Intermediate terms and derivation rules are unrestricted.
There is no assumption that all intermediate judgments have old proofs.

These are constructors for checked requests. They supply the typing,
normalization and interpretation proofs along with the syntax.
The test itself compares numbers and optional variable names using
decidable equality. Recognizing arbitrary raw terms, finding their
normalizations and deciding all old judgments are outside this result.

## Check the boundaries

* [The packet cases](../../../Examples/NativeBitCases.lean) recover
  the original dependent typing judgment with the first projection
  still in its type, and the original beta equation. The earlier
  false equation is the exact failed request. A computed index
  containing another payload works when its normal form agrees.
  Two distinct slots over one index still fail equality, and a
  payload at s(x) fails membership at d(x).
* [The mixed derivation](../../../Examples/NativeBitMixed.lean)
  adds a slot of the same type, supplies a branch selecting the old
  slot over a new leaf, and specializes a weakened equation. The
  original payload survives. Mistaking it for the new slot gives a
  syntactically different term. The equation also crosses the branch
  by computation and transitivity before recovery.
* [Two limits](../../../Examples/NativeBitLimits.lean) explain the
  quantifiers. In a single coloring some pair among two slots and t
  must collide. A second independent index variable also invalidates
  the convention of assigning zero to every index variable. The
  two roots coincide then, but assigning one of them one refutes
  equality. This rules out that convention alone.

Varying the independent roots between zero and one repairs separation
for index words in the same model. Assigning all zeroes separates
constructor shapes, then assigning one root a one distinguishes the
leaves. The proofs `evaluate` and `distinguish` concern words alone.
[Issue #996](https://github.com/VladimirMarko/conaled/issues/996)
tracks the dependent telescope and reindexing problem.

Replay with `lake build Examples.NativeBitMixed Examples.NativeBitLimits`.
