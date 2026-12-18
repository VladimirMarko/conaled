# What is application for a hole?

Take the expression `pair x x`. Abstract its first occurrence and apply the
result to `y`. You get `pair y x`. Bind the name `x` and apply to `y` instead
and you get `pair y y`. In [the checked example](../../Examples/OpenContexts.lean)
each branch introduces a local variable. Neither operation captures it.
An argument with two free uses can also replace the first occurrence.
Its uses occupy one contiguous block before the surviving `x`.

For #743 and #1430, keep **composition by substitution** as the common
operation. Specify whether the inputs are addresses, names or dependent
assignments. This decides what can be exchanged, copied, discarded or
reused after an edit. A derivative gives us a particularly useful linear
case of abstraction. The distinction already matters with two leaves.

## Abstraction with an inverse

For a container P, `extra P` adds a distinguished position to each shape.
A [linear map](../../Applications/Containers/Linear.lean) chooses an output
shape and a bijection from input to output positions. Follow the extra
position through that bijection and remove its image. This gives a map
into the derivative. Reinsert the image to recover the original map.

Iterating this argument gives [an equivalence](../../Applications/Containers/Abstraction.lean)

```text
Linear (inputs P n) Q  ≃  Linear P (holes Q n)
```

Both inverse laws are those of `curry P Q n`. On values, `uncurry_apply`
executes the inverse by nested plugs. The proof uses factorization of a
single inverse through plug, then induction. Hence `beta` recovers running
the original map with all n extra inputs. Zero leaves the map unchanged.
This is a currying law for adjoining positions. It supplies no general
function object or object-language evaluator for lambdas.

The second equivalence, `frames`, records an output shape, an injection
of argument numbers into its positions and labels on the complement.
Argument zero is removed first and plugged back last. By `apply_frames`
the result equals simultaneous filling in argument order. In the example,
swapping two addresses is invisible on two equal arguments and observable
on false and true. Retaining the ordered injection lets the same body
accept both calls.

## From plugging to a language

[OpenTerm](../../Applications/Containers/OpenTerm.lean) uses the existing
scoped syntax. Its ports count free uses in traversal order. An exact
term uses every name exactly once. For such terms a partition of the
new names across replacement terms suffices to preserve exactness.
Grafting replaces the selected name, encoded by `none`, and tags the
other names and argument names on opposite sides of a sum. For finite
exact terms the result has n + m − 1 ports. The count follows from the
cardinality of this sum, since the original names form an option type.

The two unit laws remove redundant tags. `graft_assoc` compares the two
nestings in one final namespace, and `graft_exchange` permits permuting
the surviving outer names and the inserted names independently. The
example swaps the two inserted names while leaving the outer port fixed.
Ordinary substitution already handles reuse
and weakening. Its port list is a concatenation of argument lists in
use order. A selected site instead gives a prefix and suffix fixed for
every argument by `splice`. Installing the old variable restores the term.
Agreement on used names suffices for the same substitution result, as
the example with the unused Boolean shows.

[instantiate](../../Applications/Containers/Telescope.lean) uses a frame
on the set of names to rename a scoped body. The theorem `application`
identifies the assignment with iterated plugging. For a repeated name
this plugs one **name** that feeds multiple occurrences. A frame on names
alone cannot edit just one of those occurrences.

## A sensitivity test

Given a smooth consumer with a certified first derivative, feed its
coordinates from a finite environment according to their names. This
wiring is continuous linear. Compose its derivative with the consumer's
and use [one-hole decomposition](../../Applications/AD/HoleSensitivity.lean).
[Occurrence.selected](../../Applications/AD/Occurrence.lean) restricts
the sum to the fiber of one name in a term's ordered free uses. Each term
in the sum varies just that occurrence with the others frozen.

Multiplication wired to the same x twice gives x u + x u in direction u.
An unused name gives zero. The [one-coordinate square control](../../Examples/RepeatedSensitivity.lean)
also checks that the second derivative on two unit directions is 2,
although there is no injection of two addresses into one position.
Revisiting a coordinate inside a nonlinear primitive survives even when
the external syntax has only one port. See #1330. We supply the consumer
separately. A differential lambda calculus would still need syntax for
linear application, reduction laws and a semantics respecting them.

## Dependent application and repair

A telescope here is a nested dependent sum of assignments. A body over
it returns a value of the goal at each assignment. Supplying a head
specializes both the remaining inputs and the result. With a head
depending on k, keep k alongside the remaining assignment. In `awaiting`
the next input is in Fin (2k + 1) and the output expression uses those
same names. Supplying the last index agrees with one simultaneous call
by `finish`, an instance of composition of reindexing.

In the [author file](../../Examples/OpenContexts.lean), `layout` holds a
side and a proof that the base address is below one. The same declaration
works at every size. Shrinking the maximum from 2 to 1 invalidates the
other address 2. Changing it to 1 regenerates its bound proof with the
same tactic. This takes one address edit after the size edit, one new
bound obligation, and no edits to the independent proof or body. Address
0 passes the same type check but changes the use list from [0,1] to [0,0].
We retain the address as data. Proof irrelevance would make proof terms
of the same proposition unsuitable for recording this choice.

Replay in the development shell with the integrated modules built.

```sh
lake env lean Examples/OpenContexts.lean
lake env lean --stdin <<'LEAN'
import Examples.OpenContexts
open Examples.OpenContexts
#check atSize 1
#check awaiting
def stale := atSize 1 ⟨2,by decide⟩
LEAN
```

The first command should pass. The second prints the residual types and
should fail on the false bound 2 < 1 + 1. The successful file checks both
the repaired trace and its disagreement with the other valid choice.
These are scripted edits, with one deliberate rejection and one repair.
They measure logical dependencies only. No cache reuse, elaboration time
saving or independent author comparison was measured.

For #900, retain explicit residual goals and inspectable assignments.
Compare the [packet trial](language-programme/graft.md) in #1267 and #1270.
Its [metavariable certificates](../../SquareKit/DependentMetavariableCertificates.lean)
require a context derivation and typed argument derivations at each call.
Here Lean checks a family of host values directly. The scoped terms track
binding but carry no object typing derivations. A useful next author test
is to show the changed assignment alongside the residual goal, since
even a solved goal can leave the wrong choice. This evidence supports a
library interface and leaves frontend selection open.
