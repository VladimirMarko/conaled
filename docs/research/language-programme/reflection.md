# Recovering old proofs after adding branches

For a fragment of the old projection language we can decide, by
comparing numbers, exactly which judgments the whole native branch
theory proves. On success we can build an old derivation. The comparison
is independent of the size, intermediate terms and rules of the new
derivation.

Three distinctions matter.

* [Raw syntax](../../../Examples/NativeBitRetraction.lean) has a
  retraction. Leave every old operation in place and send every new one
  to the old type N. This proves that inclusion is injective.
* No syntax retraction can carry **every** new proof to a proof of
  the retracted judgment. In the telescope x : N the false leaf has
  type B(x). Its image would give an old term there. At x = 0 the
  [sparse interpretation](branch-model.md) of the whole old theory
  rules this out. This uses just one new row. The failure of general
  model expansion alone would not have settled the translation question.
* [Reflection](../../../Examples/NativeBitReflection.lean) asks only for
  old conclusions. The intermediate terms may have no possible old image.
  Recovering the conclusion need not reproduce the way it was proved.

The [independent input comparison](colors.md) extends this test to membership and
equality of payloads supplied separately at the same index.

## Ask a question

A `Request` contains syntax and natural numbers. Each question lives in
the telescope with one index variable. An index expression is built
from that variable, either unary declaration s or d, or a first projection.
For an index e, start with the payload t(e). A layer pairs the current
payload with s(e) at the family B, then takes the second projection.
Take any number of layers. A first projection packs this result once
more and projects its index. Indices can contain arbitrarily many of
these constructions.

| Question | Judgment | Success condition on reduced indices |
|---|---|---|
| `equal x y` | x and y equal at N | x = y |
| `fibers x y` | B(x) and B(y) equal as types | x = y |
| `member x n z` | the n-layer payload of x has type B(z) | s(x) = z |
| `same x n y k z` | the two payloads are equal at B(z) | s(x) = z and s(y) = z |

`Request.claim` builds the actual judgment, retaining all projections.
`check` returns a Boolean. `exact_check` relates it to existence of
an old proof. `iff` relates that existence to existence of a new proof.
`certify` takes a successful comparison and `recover` takes a derivation
with no proof holes. Each returns an old derivation of the exact claim.
All structural rules, imported judgments, typed assignments and branch
equations remain available in the new proof.

## Why numbers suffice

The [separating model](../../../Examples/NativeBitSeparation.lean)
evaluates the variable at zero. Interpret s(n) as 2n+1 and d(n) as
2n+2. The old presentation specifies types for these operations and
imposes no arithmetic identities on them. Odd and positive even results
identify the last operation. Cancelling it recovers its argument. Zero
identifies the only variable. Thus these numbers uniquely encode words
in the unary operations.

Let B(k) contain just the number k. Then t(e) must return the number
coding s(e), and both new choices are available. The soundness result for
the **entire** extended table makes this a necessary test even if the
derivation uses hypotheses in an imported telescope that have no old
substitute at the final scope. Equality of two singleton predicates
forces equality of their indices by testing membership of one index.

The reverse direction uses [old normalizations](../../../Examples/NativeBitNormalForms.lean).
Derive the typing and reduction of every input by recursion. For a second
projection, the original type still depends on the first projection.
Use first beta, congruence of B and conversion to expose the intended
fiber. Second beta then reduces the payload. Equality of codes identifies
the remaining words, so transitivity, symmetry and conversion produce
an actual old proof. The normalizer needs no general eta law.

The intended numerical model alone would give a wrong test. Doubling
after successor and taking two successors after doubling agree at every
natural input. The tagged model separates them and proves that no
extended derivation of this equation exists.

## Which evidence survives

The [detour](../../../Examples/NativeBitDetour.lean) compares the
second projection of a packet with its original payload. It weakens
an old proof under an extra variable in B(x). A new section fills that
unused slot even though an old term for it is impossible. It also
instantiates the original open packet beta proof at a branch with
distinct arms, one an old t application and one a new leaf. Transitivity
goes through that mixed projection. Re-importing the recovered proof
gives a different final inference. `changed` distinguishes the trees by
that inference alone.

## First unsupported context

[Add a free payload](../../../Examples/NativeBitReflectionLimit.lean)
in B(s(x)) instead of building the payload from t. The tagged model
now validates its equality to t(x) on every fitting assignment, simply
because the fiber is a singleton. In the packet model at x = 0 the
independent payload may be zero and t(0) is one. Both models extend.
The latter refutes the judgment even in the new theory. This is a failure
of the proposed criterion beyond its grammar. General reflection remains
open, including contexts with independent payloads, arbitrary dependent
families and neutral pairs.

Replay with `lake build Examples.NativeBitDetour Examples.NativeBitReflectionLimit`.
