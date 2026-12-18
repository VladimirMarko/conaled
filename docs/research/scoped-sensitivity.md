# Which derivatives survive sharing?

Consider two scalar expressions with the same ordered free names.

| Body | Independent inputs | Slopes at the shared input (x,y,x) |
|---|---|---|
| x y + x | a b + c | y, x, 1 |
| x + y x | a + b c | 1, x, y |

They agree at every ordinary environment. Every ordinary derivative agrees
too, even after substituting one body for the other throughout a larger
scalar term. Yet feeding 1, 0, 0 gives different values. At y = −1 the
first occurrence contributes −1 in one expression and +1 in the other.
Both derivatives with respect to x vanish. [The controls](../../Examples/ScopedSensitivity.lean)
check equality of the compiled maps, separation, the first slopes and
cancellation. Even keeping the ordered names alongside the shared map
cannot recover which use contributed what.

For #743 and #1437, keep two interpretations connected by a theorem.
Use independent occurrences to explain contributions. Use shared maps
to identify interchangeable computations. The connecting operation
is precomposition with the map that copies a name to each of its uses.
The chain rule below determines precisely how the finer observation
passes through substitution.

## Substitution before sharing

Write P(t) for the finite list of free occurrences of t, using its indices
as addresses. Let a(i) name occurrence i. Our syntax is the existing
[scoped expression type](../../SquareKit/DependentTheoryMaps.lean)
at one signature with one scalar sort. It has variables, addition,
multiplication, primitive squaring and a nonrecursive let. Only the
second child of a let binds a local. Bound references never consume a
free coordinate.

For a substitution σ assigning terms to names, the addresses of t[σ]
are canonically enumerated by dependent pairs

```text
(i,j)    i in P(t),  j in P(σ(a(i))).
```

[The equivalence address](../../Applications/AD/ScalarSensitivity.lean)
uses the order of the outer occurrences, then the order inside each
replacement. The proof enumerates all pairs, rules out duplicates and
shows that reading their inner names gives exactly the substituted
list. No order or decidable equality on names is needed. A copied
argument has separate blocks even when all the labels agree. A name
absent from t contributes no block. For a single marked use,
[OpenTerm.splice](../../Applications/Containers/OpenTerm.lean) instead
gives a fixed prefix and suffix. Installing a product at one of two
uses yields three occurrences. Substituting it at both yields four.

The compiler constructs a smooth consumer C(t) with one real
input per address. The subtype `SmoothMap` pairs a certified DMap
with a proof of infinite differentiability. Addition, multiplication
and squaring preserve it. Theorem `smooth` transfers this guarantee
to the shared map by composition with a continuous linear map.
The independent substitution law, `independent_subst`, is

```text
C(t[σ])(z) = C(t)(i ↦ C(σ(a(i)))(j ↦ z(i,j))).
```

On the left the equivalence puts the array of pairs in traversal order.
Crucially z is **arbitrary**. Two copies of the same replacement can
receive unequal inputs. Agreement restricted to ordinary environments
would be insufficient, as the opening example shows.

### Why the binding case works

[ScalarTerm](../../Applications/AD/ScalarTerm.lean) folds the syntax
against operations, including a continuation for the body of a let.
Renaming and substitution commute with this fold. The proof lifts
assignments by preserving the fresh local and weakening every old
replacement. This is where capture avoidance enters.

To construct C(t), evaluate on a stream of differentiable coordinate
projections. A free use reads the next value. A let evaluates the
definition and supplies a reader for the local that returns its value
without advancing the stream. `simulate` shows that evaluating the
resulting maps at any point agrees with reading scalar inputs.
`read_values` proves agreement with ordinary evaluation on repeated
name assignments. The model assumption used here requires scalar bind
to apply its continuation. The stream interpretation supplies its own
binding operation.

The stronger `fusion_subst` proof compares two traversals. One runs the
substituted syntax. The other reads one replacement block per outer
use and feeds their results into the outer term. The invariant tracks
the remaining input and allows an arbitrary suffix on the second
stream. The binary step therefore composes by concatenation. The
local in the binding step consumes an empty block. Applying fusion
to identity substitution proves `suffix` for any full-width input,
so the arbitrary fallback for an empty stream is never needed in the
factorization. This proves the independent law without requiring
distinct variable names.

## The link to operads and clones

The pair of interpretations suggests a familiar distinction. In
[Curien, *Operads, clones, and distributive laws*, §4](https://arxiv.org/pdf/1205.3050#page=8),
substitution can be organized using ordered inputs, permutations or
arbitrary maps of finite sets. The last choice allows copying and
discarding. Here the independent law has the form of operadic
substitution into disjoint blocks. The shared law has the form of
substitution in a clone, where every argument can use the same context.

The link is checked on maps. Given a naming a from positions to names,
write T(a) for precomposition with the corresponding wiring. Then
`tie_id` and `tie_comp` give T(id) = id and T(b) T(a) = T(b ∘ a).
`compile_rename` identifies this action with renaming a term. Given
a block composite with independent input pairs (i,j), choose any
assignment a(i,j) of the pairs to one common environment. By
`tie_blocks`, applying T(a) to the composite is equivalent to first
applying T(a(i,−)) to each inner map and then supplying their tuple
to the outer map. This proves `compile_subst` directly from
`independent_subst`. Sharing across blocks needs no separate chain rule.

The comparison concerns the substitution laws. We have not constructed
an abstract operad or proved a free completion theorem. In particular,
a let retains one block for its definition even if it is used several
times. Inlining can change this arity. The independent interpretation
therefore depends on the presentation of a let.

## One path before any summation

The [restriction theorem](../../Applications/AD/ScalarSensitivity.lean)
`restrict_comp` applies to any finite family of differentiable real
consumers with the displayed factorization, including heterogeneous
block sizes. Freeze all inputs except (i,j). Only block i changes.
As functions of the new scalar, the restriction of the composite is
the outer restriction at i composed with the inner restriction at j.
The proof uses the two plug laws at and away from the hole.

Differentiating this equality gives `slope_comp`. At a shared
environment x, let w(t,x,i) be the derivative in occurrence i with
all other coordinates frozen, and y(v) the value of σ(v) at x.
The specialization `weight_subst` says

```text
w(t[σ], x, (i,j)) = w(t, y, i) · w(σ(a(i)), x, j).
```

This equality holds separately for each path. Reindexing the first
derivative by the address equivalence gives `path_sum`. Multiply each
product by the direction at the inner name and sum over i and j.
The inner and outer variables need not have the same type. Only the
final environment in this shared calculation needs a finite name type.

This gives #1330 a first-order comparison with an address witness.
The result concerns one selected path. Higher derivatives may visit
one coordinate repeatedly, as in the [one-coordinate square](../../Examples/RepeatedSensitivity.lean).
An enumeration by distinct holes cannot account for those visits.

## What is lost and what composes

Precompose C(t) with x ↦ x ∘ a. The resulting DMap is `compile t`.
The theorem `factor` identifies its primal with ordinary evaluation.
Three consequences give different guarantees.

1. **Reflection of equality.** For a fixed naming map between finite
   types, `faithful` proves that this precomposition is injective on
   all scalar DMaps exactly when the naming map is injective. Extend
   any independent input to an environment on unused names. Conversely
   a collision makes two distinct coordinate projections agree.
   The necessity statement quantifies over all consumers. A restricted
   class of consumers may need less.
2. **A complete first-order observation.** At a fixed environment,
   `observe` characterizes equality of shared derivative maps by equality
   of the sums of w over each name, even across different shapes.
   Test on the individual name directions for necessity. Expand any
   direction in that basis for sufficiency. This criterion says nothing
   about equality of primal values at the point.
3. **Substitution respects shared equality.** By `contextual`, two
   assignments of terms give equal compiled maps in every outer term
   exactly when the assigned maps agree name by name. One direction
   uses `compile_subst`, the other uses variable contexts. These tests
   observe shared maps. Allowing inspection of syntax or a single
   independent occurrence would change the question.

## Let and the cost of authoring

In the [example file](../../Examples/ScopedSensitivity.lean) a single
definition can be used at all three levels.

```lean
def product := mul y y
def twice : Term (Fin 1 ⊕ Unit) := add (.var (.inl 0)) (.var (.inl 0))
def shared := letE product twice
```

| Presentation | Free coordinates | Value |
|---|---:|---|
| let x = y y in x + x | 2 | 2 y² |
| (y y) + (y y) | 4 | 2 y² |
| let x = square y in x + x | 1 | 2 y² |
| let x = y y in y | 3 | y |

The bound uses of x are local. `beta` proves equality with inlining
for both value and derivative. `let_rule` calculates the derivative
by extending the environment with one value and the direction with
one tangent. The unused definition still has two syntactic inputs.
Its first weight is checked to be zero. A nested let checks that the
inner local wins. These counts concern free coordinates. No runtime
allocation or evaluation count follows from equality of DMaps.

In [the earlier example](../../Examples/OpenContexts.lean) the author
wrote a two-projection multiplication DMap separately from a pair of
leaves, supplied the wiring, then simplified the restricted derivatives.
Here `mul y y` determines the projections, wiring and agreement proof.
Inlining takes one application of `beta`. The shared derivative example
uses `let_rule` and reflexivity. There is a price for this reuse. The
library implements stream simulation and fusion once, a new primitive
needs interpretation laws, and the author still writes the explicit
scope injection for a bound use. Some concrete slot examples needed
explicit Fin sizes because numeral inference did not reduce the computed
length. This is a source comparison, with no controlled timing claim.

Replay with `lake env lean Examples/ScopedSensitivity.lean` in the
development shell after building dependencies. The rejection controls
are proofs of impossibility or inequality in the same checked file.
The path formulas cover first derivatives in this single-sorted
real fragment. It supplies no general function spaces or operational sharing
model. Keep independent inputs for provenance-sensitive work and use
shared equality for substitutions that only require the compiled map.
