# When a branch extends an old model

In the [native bit experiment](native-bit.md) an author added two
operations with output in B(k) for **every** index k. The older
operation t produces a member only at indices of the form s(m).
In the two original examples s(m) = m+1. Can every interpretation
of the projection theory supply the two new operations?

**No.** In the family of models below an extension exists exactly when
there is a section of B. Use the same section twice if the outputs may
coincide. If the author supplied two sections, evaluating the two
operations recovers those exact functions.

[The characterization](../../../Examples/NativeBitSections.lean)
quantifies over extensions with the same ambient carrier, type predicate,
membership and interpretation of every old expression at every assignment.
Only soundness of closed derivations is required of an arbitrary extension.
The two directions have different proofs.

* Given any such extension, interpret each choice row in the actual
  one-variable telescope at k. The old N admits that assignment and
  the included B variable has its old meaning. Reading out the number
  gives a section, regardless of how the new operations were implemented.
* Given the sections, keep the old operations and supply the six new
  ones. Interpret Bit by the two truth values. At a true flag select
  the high value, at a false flag select the low value. The typing
  row admits arbitrary elements of the same fiber, including unequal
  arguments. Both computation rows hold as equalities.

For the sparse model B(k) is Fin k, encoded by the numbers below k.
Take t(m) = m. A section at zero would give a natural number below zero.
For packets B(k) is Fin (k+2), with t(m) = m+1. Both use the original
[declaration data](../../../Examples/NativeBitSetting.lean) for t.
In both examples d doubles the input. The general proof permits any
interpretations of s and d because the old declarations impose no
arithmetic equations. C is a singleton represented by
the number zero and u returns that number. The old interpretation checks
the **whole projection presentation without eta** for both families.

## Interpreting a table once

[Algebra](../../../SquareKit/DependentContextualSemantics.lean) interprets
raw syntax in a single carrier. For every operation, each argument can
depend on precisely the slots bound there. Renaming precomposes the
environment. Substitution evaluates the components first, including
under binders. This gives a usable meaning to intermediate expressions
even before we know whether they are well typed.

A telescope denotes assignments satisfying membership at every variable's
lookup type. Context judgments impose no further condition. In particular
validating a context does not produce a point or independently check
formation of all its entries. A type judgment asks for the type predicate,
a term judgment asks for membership. Equations require the corresponding
condition on the left and equality of denotations, so the right inherits
it. All of these are conditional on a fitting assignment.

* `structural` interprets the actual structural rules. Restriction
  of environments gives weakening. Equality at a type justifies
  replacing a family argument even when the family varies.
* `valid_instance` turns a row valid at all fitting assignments into
  validity at the substituted arguments. The component premises
  make the evaluated tuple fit. `sound` uses the enumeration in each
  application to recover all components. `assignment` gives the
  same action on environments for independently typed substitutions.
* An open derivation requires validity of **each** hypothesis at every
  fitting assignment in its own context. This is a semantic condition.
  Constructing an open derivation in a different context still requires
  the [syntactic stability premise](../../../SquareKit/DependentContextualAxioms.lean).

## Where the old rules matter

The [values](../../../Examples/NativeBitValues.lean) are finite trees
of numbers, bits and pairs. Types are predicates on those trees. The
ambient carrier contains both. Membership excludes a predicate in a
term position. Raw operators can return defaults on malformed inputs.
For instance, taking the first field of a non-pair returns zero.
On well-typed arguments `parts` recovers both actual components
with the second in the fiber of the first.

There is a subtlety in interpreting type equality by equality of
predicates. The family in a pair formation rule may agree with another
one only **on members of the domain**. The predicate for a pair first
requires membership of its first field. Thus `product_eq` needs family
equality only there. [Projection congruence](../../../Examples/NativeBitPrior.lean)
gets that premise by extending the environment with a member.
No comparison at malformed arguments is required.

`prior_valid` checks structural, projection, declaration and both
congruence tables by induction on the given derivation. The
[expanded interpretation](../../../Examples/NativeBitExpansion.lean)
agrees on arbitrary old syntax by induction under the binders.
Consequently the entire imported part of the new table is valid.
The remaining proof checks only the new rows.

## From the projection to the machine

[Agreement](../../../Examples/NativeBitAgreement.lean) instantiates the
model with zero and the index itself as the two sections. They agree
at zero. The actual program computes x+1, where they always differ.
For every finite policy p, input x and bit b, evaluation of the entire
second projection gives the value at x+1 of the leaf selected by b.
`packet_assignment` verifies that substituting the policy fills all
input slots of the old telescope. The typing result keeps the original type depending on the first
projection. The value proof interprets the old beta law applied to the
new policy through a typed assignment.

`unused_input` evaluates the lifted substitution under the unused
binder and supplies the opposite bit there. The original bit still
controls the result. Swapping the leaves changes the answer on every
input. A redundant nested test keeps the answer but changes the emitted
syntax. `agreement` compares the semantic fields with execution after
[readback](../../../Examples/NativeBitPacket.lean) and with the original
[packet machine](../../../Examples/IndependentPacket.lean), preserving
every stack tail. No evaluator for arbitrary eliminator syntax is assumed.
The [eliminator comparison](split-semantics.md) now evaluates that entire
target independently, including programs with the same readback and
different results.

The counterexample rules out universal expansion already within these
models. It does not give an old judgment with a new proof. The [reverse direction for derivations](reflection.md)
holds for a fragment by using a different model. Other semantics
may also need more than a section, for instance a compatibility law
with reindexing beyond ordinary substitution.

Replay with `lake build Examples.NativeBitAgreement`.
