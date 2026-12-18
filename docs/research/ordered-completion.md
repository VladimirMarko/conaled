# What follows from allowing a name twice?

For [raw scoped expressions](../../SquareKit/DependentTheoryMaps.lean),
allowing arbitrary finite naming has a universal property. Every
interpretation of exact expressions that preserves the variable,
bijections and disjoint substitution extends uniquely to general
substitution. This statement includes signatures with binders.

It does **not** follow that a let equals its expansion. Two checked
interpretations disagree over that equation.

| Term | Ordered free uses | Real value |
|---|---|---|
| let x = y y in x + x | y, y | 2 y² |
| y y + y y | y, y, y, y | 2 y² |

The first interpretation is a countermodel to deriving this instance
of inlining from the structural laws. The second validates inlining
including the derivative. Both extend interpretations of exact syntax.
The difference concerns what an interpretation observes.

## The extension problem

[Curien, §4](https://arxiv.org/pdf/1205.3050#page=8) distinguishes
substitution with ordered positions, with permutations, and with all
finite maps. We start at the stage admitting permutations. Positions
still have their traversal order. Renaming the inputs of a multiplication
does not assert that multiplication is commutative.

Fix a finite-arity binding signature S, with any set of operation
symbols. An operation with inputs I is an expression with exactly
one free use of every i in I. A binder may use its own locals as often
as it likes. Operations are raw syntax with local slots encoded by
finite indices. In particular we impose no equations on primitives.
The variable at a singleton is the unit. Substituting operations with
inputs J(i) into an exact operation produces one with inputs

```text
Σ i : I, J(i).
```

The tag i keeps different blocks disjoint. [The construction](../../Applications/Containers/Completion.lean)
proves closure, both unit laws after removing singleton tags, and
associativity after reassociating nested pairs. These operations are
available before any map identifies two names.

A target D supplies, for each finite name type V, a type D(V) of
operations. It has variables and simultaneous substitution satisfying
left and right unit and associativity. Substitution by variables
induces reindexing along every function between finite types. This
is the finite-context form of a single-sorted clone. Finiteness is a
property here, with no preferred enumeration. There is no requirement
for D to interpret binding symbols as special higher-order operators.

A linear interpretation L takes exact expressions to D, preserving
the singleton variable, exchange by any bijection, and the disjoint
composition above. A full interpretation M takes all expressions to
D, preserving variables and substitution. The theorem `universal` gives

```text
Model S D  ≃  LinearModel S D.
```

The forward map is restriction. The inverse uses only the given L and
reindexing in D. Theorem `natural` shows that extending and then applying
a substitution-preserving change of target agrees with changing the
linear interpretation first. One checked example forgets the derivative
of a certified map to retain its real function.

This is a free cartesian completion for this particular family of
exact operations. We do not assume an arbitrary operad admits this
syntax decomposition. Nor do these interpretations classify maps of
binding signatures or models of a chosen equational theory.

## Why the proof works

Let p be the ordered list of free uses of a term t, including repeats.
Number those uses from zero and let a send each number to its original
name. There is a unique term u with these numbers in order for which
renaming by a gives t.

The difficult part is under a binder. In `lift_ports` a candidate
replacement list has to map back to the original list. The proof splits
it into uniquely determined blocks in child order, then recurses.
Each local slot has an empty block and a fixed lift of its own. New
free names remain on the other side of the sum. Thus a repeated name
can be separated without making any local slot free. This argument
works for unused names and operations with no free uses as well.

The canonical presentation is u together with a. For arbitrary exact
presentations (s,a) and (t,b), `same_iff` gives the exact structural
equality criterion. There must be a bijection e between the independent
inputs such that renaming s by e gives t and b ∘ e = a. This also
explains why the construction needs exchange.

To extend L, apply L to u and reindex the result by a. The criterion
makes this independent of the exact presentation. To substitute,
first take a separate tagged copy of the replacement for every
occurrence. Compose those independent operations and only then map
each pair to its final name. Target associativity gives the required
substitution equation. Conversely every full interpretation preserves
reindexing because it preserves substitution by variables. It is
therefore forced to agree with this construction at every term.

## Does the derivative follow the same addresses?

[Path coherence](../../Applications/AD/PathCoherence.lean) checks this
for the [scalar fragment](scoped-sensitivity.md). An outer operation
receives a middle substitution σ followed by an inner substitution τ.
Expanding the first substitution before the second yields an address
of the form ((i,j),k). Expanding the replacements first gives
(i,(j,k)). The type of k depends on the middle name. The left route
transports k along the name-preservation equation before reassociation.

The proof compares the two enumerations as lists of triples by
associativity of flattening. This is stronger than agreement of
cardinalities. At a fixed rank, `coherent` retains the triple, the
final variable and the product of the two one-path weights on each
route. Each product is the weight at that rank by the earlier
single-path theorem. Substitution associativity then identifies the
two weights. No summation or cancellation argument is involved.

The [eight-address client](../../Examples/OrderedCompletion.lean)
has outer names false, true, false under a let, middle block sizes
2, 1, 2, and inner sizes 1 for false and 2 for true. Every final name
is the same. Checking only those names would miss any permutation of
the eight paths. The client checks their actual order and the
contribution comparison at every rank. This establishes first-order
coherence. It does not address higher repeated visits in #1330.

## Equality introduced by interpretation

The [semantic comparison](../../Applications/AD/WiringKernel.lean)
connects the canonical exact presentation directly to the consumer
from #1437. The theorem `independent_meaning` allows unequal inputs at
copies of a name. The full compiled interpretation uses certified real
DMaps as a substitution target. Its substitution is composition with
a tuple of maps. The target laws hold by equality of primal functions,
which suffices because the certified Fréchet derivative is unique.

For a naming a from I to V, write T(a) for precomposition by copying
the corresponding inputs. An independent assignment z comes from a
shared environment precisely when it is constant on each fiber of a.
For sufficiency choose one value for each used name and zero for
unused names. Therefore

```text
T(a) f = T(a) g  ↔  f(z) = g(z) for every compatible z.
```

The theorem `joint_kernel` also compares different arities. Take the
disjoint sum of their input sets and require compatibility for the
combined naming. A name appearing on both sides must receive the
same value. This handles inlining even when the two independent
domains have different sizes.

At one fixed environment, `tangent_kernel` compares only the actions
of the two derivatives on compatible directions. Equivalently, for
compiled terms, compare the sums of weights over each name by
[`observe`](../../Applications/AD/ScalarSensitivity.lean). The square
and zero agree in value and derivative at zero but differ at one.
Conversely the terms x y + x and x + y x give the same shared map and
the same ordered names while disagreeing on the independent assignment
(1,0,0). Equality of independent maps, equality after wiring, and
agreement to first order at a point answer different questions.

## Decision for #743

Use the extension theorem for interpretations of raw scoped syntax
when the exact fragment is easier to interpret and check. Use
`joint_kernel` to compare shared scalar functions and `coherent`
when the individual occurrence is evidence. Two nearby constructions
illustrate the limits of that recommendation.

* The [container adjunction](../../Applications/Containers/Abstraction.lean)
  moves distinguished positions across a linear map with a position
  bijection. The extension theorem instead fixes an interpretation
  and asks how it must act on repeated and unused names. Its proof
  needs the scoped lifting lemma. Neither theorem proves the other.
* In [#376](open-system-wiring-implementation.md), the chosen wiring
  diagrams require bijections of combined ports, following
  [Vagner, Spivak and Lerman, Definition 3.1](https://arxiv.org/pdf/1408.1598#page=9).
  The same fanout map is accepted for naming scalar inputs but fails
  diagram admissibility. The example also checks that it fails to
  reflect equality on all independent scalar consumers. The raw routing
  functions have a wider domain than the admissible diagrams.

These comparisons identify reusable local laws. They provide no
ranking of candidate architectures for the library. In particular the
countermodel to inlining and the fanout rejection would both be lost
by treating every instance of substitution as the same equality.

Replay the checked clients with `lake env lean Examples/OrderedCompletion.lean`
in the development shell after building dependencies.
