# Which derivative laws survive a change of observation?

[Programme under #743](https://github.com/VladimirMarko/conaled/issues/743),
18 December 2026. Start each comparison with two independent calculations.
Specify what a caller can observe, then ask whether a common proof still
computes both answers. A counterexample should tell us which extra data
or law a caller needs.

## What we learned from holes

[Linear abstraction](open-contexts.md) turns filling a selected position
into application. Reusing an argument adds a choice of names for the
positions. [Free completion](ordered-completion.md) explains why variable
substitution then works for raw finite binding signatures. It gives no
general licence to duplicate a resource. Even for scalars, inlining a let
can change the number of independently perturbable inputs.
[Shared derivatives](scoped-sensitivity.md) add contributions over each
name. Opposite contributions can disappear. Retaining the individual
addresses supports a different question about which use mattered.

This route supplies a first-order control for the programme. It gives no
partition formula for higher derivatives and no reason to expect that
the same notion of position accounts for smooth spaces or parser states.

## A test independent of syntax

For [#1333](https://github.com/VladimirMarko/conaled/issues/1333) take
real normed spaces, every direction u, and the update x ↦ x + t u at
a fixed real scale t. Given a [certified differentiable map](../../Applications/AD/Core.lean)
f, ask for an output edit d satisfying

    f(x + t u) = f(x) + t d(t,x,u).

At t = 1 this forces the exact finite difference. At zero it says
nothing. Even the rule that always emits zero is regular and wrong
for the identity. Require the proposed edits for each fixed x,u to
converge to their value at zero. Then **the entire family is unique**.
For nonzero t cancel t. At zero the ordinary line derivative theorem
identifies the limit with Df(x)u. [`secant_limit` and `secant_unique`](../../Applications/AD/Secant.lean)
use the existing Fréchet certificate. Directional limits alone would
not establish Fréchet differentiability.

A second edit v starts at the updated input. Thus regularity means

    d(x,0) = 0
    d(x,u+v) = d(x,u) + d(x + t u,v).

[Regularity](../../Applications/Incremental/Regular.lean) follows for
arbitrary change objects if both updates respect zero and batching and
each output update is injective in its edit. It also composes without
injectivity. Expand the outer increment using the two inner emissions,
then replace the updated intermediate value by the inner map evaluated
on the updated input. This uses exactly the existing
[update equation and composition](../../Applications/Incremental/Core.lean).
At scale zero linearity gives regularity. For every t the ordinary
composition of these change maps agrees with taking the scaled
difference of the composite. At zero this uses the analytic chain rule.

For multiplication the result is x v + y u + t u v. At (2,3) with edit
(1,2), the tangent is 7 and the finite increment is 9. Squaring the
result next gives the edit 12 d + t d² with d = 7 + 2t.
[The checked examples](../../Examples/ScaledChange.lean) compare with
the native tangent and [finite ring rules](../../Applications/Incremental/Arithmetic.lean),
and replay a composite stateful implementation at unit scale.
Keep the ring rules for exact arithmetic. They need no real division.

## Where iteration breaks

Compare Alvarez-Picallo and Pacaud Lemay,
[Cartesian Difference Categories, Definition 4.6](https://arxiv.org/pdf/2011.12600#page=11).
The proposed infinitesimal extension on maps is postcomposition by
multiplication by t. This additive endomorphism acts componentwise on
products. The following comparison is pointwise, with x,u,v arbitrary.
Equality of edits means equality of the vectors themselves.

| Law | Evidence and boundary |
|---|---|
| 0, 2, 5 | The scaled update, regularity and chain rule hold at all scales. |
| 1, 3, 4 | `secant_add`, `secant_scale`, `secant_linear` and `secant_pair` give sums, scaling (including ε), linear maps (including zero, identity and projections) and pairing. |
| 6 | For f(x) = x² the first edit is 2xu + tu². Its edit at (x,u) in direction (0,v) differs from the required d(x + tu,v) by the signed difference t(t−1)v². `first_correct` certifies the intermediate map and `vertical_iff` proves the universal test holds exactly at zero and one. |
| 7 | At nonzero t the horizontal second difference is (f(x + tu + tv) − f(x + tu) − f(x + tv) + f(x)) / t². Exchanging u and v leaves it unchanged. This is a paper calculation. At zero one needs additional differentiability for iteration. |

A [DMap](../../Applications/AD/Core.lean) certifies one derivative.
Its derivative need not itself be differentiable. The paper's
[endpoint examples](https://arxiv.org/pdf/2011.12600#page=25) use smooth
Euclidean maps at zero and arbitrary functions between abelian groups
at one. We claim neither a full instance for DMap nor a general
construction from stateful machines. The obstruction at other real
scales already occurs on polynomials.

The first-order update equation is also the difference factorization in
[Bertram, §1](https://arxiv.org/pdf/1503.04623#page=4).
Our limit fixes x and u. Bertram's continuous factorization requires
joint continuity. [#1445](https://github.com/VladimirMarko/conaled/issues/1445)
asks how composition of edits interacts with changes of scale and
what happens when two directions have independent scales.

## Histories and admissibility

[Replay](../../Applications/Incremental/Pass.lean) recovers the final
observation from a valid state. `Map.Regular.emissions` goes further.
For any [lawful backend](../../Applications/Incremental/Stateful.lean)
implementing the same function, cancellation at the output identifies
each emitted edit. Induction and regularity identify their ordered sum
with the specified edit on the batched input. The theorem needs no
equality of internal states. It compares emissions. To also identify
sequential input updates with one update by the sum requires an action.

For integer multiplication start at (0,0). Edits (1,0) and (2,0)
both leave output zero. A later (0,1) produces 1 and 2 respectively.
Keep enough state to distinguish these continuations. Conversely,
`cancel` shows that opposite input edits give zero net emission for
any valid implementation of the real product at unit scale.
This uses total edits. In the [repair trials](repair-calculation.md)
a batch can pass validation even though an intermediate count would
be negative. Restrict replay to admissible steps or prove a separate
batch validation theorem. Replacement, eviction, storage and measured
work retain their own contracts.

## Where the calculations meet

The strongest common result is a change of indices. It tells us exactly
when a structural rule can compute part of a smooth derivative. A second
result, independent of the syntax, connects finite changes to tangents.
Neither route subsumes the other.

### Reindex before summing

1. [Mixed partitions](mixed-partitions.md) (#1329) derives the sum
   directly from evaluation in iterated dual numbers. Partition the
   differentiation labels. Feed one inner coefficient per block to
   the outer derivative. In the square test with all eight input
   coefficients one, the mixed coefficient is eight. The one-block
   term transports the input's own mixed coefficient.
2. [Partition visits](partition-visits.md) (#1330) expands each block
   along coordinates. A partition with a coordinate per block carries
   exactly the information of a word of visits together with a grouping
   refining equality of coordinates. This equivalence also reindexes
   ordered weights. Keep multiplication in visit order even if the
   blocks are enumerated in another order.
3. For structural plugging the outer positions are distinct across
   blocks. This picks out exactly the maximal grouping. In A,B,A the
   two visits to A must then belong together. Smooth substitution also
   admits two separate A blocks. The residual sum measures the cost of
   omitting these cases. For square at zero with two unit directions
   and no mixed input the missing term is the whole answer, two.

This gives a test for reuse. A caller who supplies only the word must
justify a grouping rule or sum over the compatible groupings with the
right weights. A zero residual in one calculation can come from
cancellation.

[Left derivatives](leading-hole.md) (#1334) need a different restriction.
Either matching position in aa can be filled to reconstruct aa. Only
the first consumes its head. In a product, reaching the right factor
also requires a parse of the empty word on the left. The witness
calculation retains every such parse and its ordered weight. Taking
support first would lose multiplicity. The boundary and the nullable
prefix are extra data for this client.

### Compare independent directions

The [scale calculation](independent-scale.md) (#1445) starts with
composable edits. At a fixed nonzero scale their endpoints determine
them. At zero they are additive loops. To iterate, give the two
directions independent scales s,t and keep the transported input st w.
Exchanging directions preserves the mixed answer, including on the
axes. At the origin it is

    D²f(x)[v,u] + Df(x)w.

For smooth scalar operations on finite tuples the probe theorem
identifies this with the mixed coefficient above. This is an independent
check on the two partitions of two labels. The successive limit proofs
leave joint convergence open. The failed fixed-scale vertical law
remains a separate requirement.

[Probe composition](probe-composition.md) (#1331) explains which
changes of coordinates preserve this calculation. Currying in sheaves
identifies successive probes with a product probe naturally in the
parameter. For repeated dual numbers the tensor presentation keeps
the product of the generators even over a nilpotent base. Killing
that product loses the coefficient two in (ε + η)² and collapses the
vertical lifts over each base.

[Atlas refinement](atlas-probe.md) (#1332) changes the presentation
of the target. On the smooth site a cover argument lets us lift
through an atlas after adjoining a dual parameter. Applying it twice
and comparing the refinement bibundle on principal bundles preserves
arrows and descent. The two rotations distinguished on a disk cannot
be recovered from the orbit of its centre alone. This comparison
concerns refinements inside one action presentation.

## What should the language preserve?

* [Scaled compilation](scaled-compiler.md) (#1444) shares the arithmetic
  source and stack correctness proof. At zero, one and a general scale
  the same 40 instructions use 6, 8 and 10 scalar multiplies respectively
  in the integer test. Select the handler explicitly. An exact rule
  for absolute value cannot discharge the derivative goal at zero.
* [Pass origins](pass-origins.md) (#1443) tests a stronger observation
  than value equality. Require equality for every assignment of the
  surviving labels. This composes through inlining and sharing and
  preserves grouped slopes. A fixed replacement also admits a sum
  over copies of each of its inner addresses. On the factor query,
  keeping the let costs 29 instructions against 32 after inlining.
  Neither count measures storage ownership.
* [Assignment repair](assignment-repair.md) (#1442) separates a
  well-typed substitution from a decision about which item and proof
  the author meant. Preserve the tag and ask for a decision if a name
  disappears or has several matches. Both agents got all twelve calls
  right on their first submission. The extra 492 bytes of assignment
  information bought no reduction in retries on these rows. The trial
  does not measure general author productivity.

## What survives prolongation?

The [vertical lift calculation](vertical-families.md) (#1447) works
for presented targets and their finite iterates. T(p) and the
projection at TM can disagree even on the line. Once the two
directions are ordered correctly, the equalizer remembers a pair
of velocities. The square-zero pair represents the inputs. The
independent product retains the mixed coefficient needed to recover
them. The [external tangent category](tangent-stages.md) (#1453)
uses smooth algebra stages and spaces preserving matching diagrams.
The plane gives addition and the two projections give different
additions after another extension. Their interchange is the flip.
The [smooth-site limits](probe-limits.md) alone would leave this
interchange unproved.

The [balanced tensor comparison](prolong-tensor.md) (#1448) works
for principal inputs to ordinary sheaf groupoids on the smooth
open site. The decisive facts are local lifting and the connector
between representatives. The opposite of an atlas refinement
can have no reverse chart map, and a family of identities can have
no global representative pair. Both still admit the comparison.

[Thick descent](thick-descent.md) (#1454) extends evaluation to
all principal bundles for the twice prolonged groupoid. Graphs of
the two coordinates recover transitions on arbitrary overlaps.
The resulting equivalence retains stabilizers. A smooth additive
stabilizer has four scalar coefficients, including the mixed one.

These tests use the same two infinitesimal directions. Their proofs
need different hypotheses. The equalizer calculation cannot supply
local representatives, and effective descent cannot reconstruct a
discarded mixed coefficient.

### Vertical witnesses on a quotient

An isomorphism witnessing verticality can carry an automorphism at the
base. Require its projection to be the identity. The resulting category
is equivalent to the categorical pullback along zero. For principal
bundles the unrestricted test gives the same answer via inclusion exactly
when every bundle at that parameter has trivial automorphisms. See
[the quarter-turn test and the remaining source comparison](vertical-stack.md).

## Questions for the compiler and language

For compiler passes, start by specifying the later query. If two uses
must remain separately perturbable, run the pass with independent
labels. If only their sum matters, prove that merging them preserves
that query. For contextual repair, choose a trial that forces a real
repair attempt before drawing conclusions about display cost. Keep the
[compiler programme](compiler-programme.md) as the comparison point.
