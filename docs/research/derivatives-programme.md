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

## Next independent tests

| Study | First discriminating calculation | What to retain |
|---|---|---|
| [#1329](https://github.com/VladimirMarko/conaled/issues/1329) | Evaluate square on three labels over base one with all seven other coefficients one. Expect eight including the transported triple. | Derive the partition formula from [smooth evaluation](../../Applications/AD/DualTower.lean) before comparing with positional substitution. |
| [#1330](https://github.com/VladimirMarko/conaled/issues/1330) | Compare A,B,A in [container composition](../../Applications/Containers/Composition.lean) and [weighted sensitivity](../../Applications/AD/RepeatedSensitivity.lean). | Preserve plugging and coefficient order. Several derivative blocks can hit one coordinate. Distinct holes cannot occupy one position. |
| [#1334](https://github.com/VladimirMarko/conaled/issues/1334) | In aa only the first hole consumes the head. Test an ambiguous nullable prefix. | Keep [parse witnesses](../../Applications/Languages/DecompositionBridge.lean) before counting or taking support. |
| [#1331](https://github.com/VladimirMarko/conaled/issues/1331) | Compare two successive directions and the [tensor probe](weil-tensor.md), then associate three. | The axes alone miss the mixed term. Check the limits required for a tangent category separately. |
| [#1332](https://github.com/VladimirMarko/conaled/issues/1332) | Refine an atlas before and after [double prolongation](../../Applications/Orbifolds/MixedQuotient.lean). | Track arrows, stabilizers and descent. Identify why a prolonged cover remains covering. |

Start next with #1329 to give #1330 an independent smooth reference.
The parser and geometric tests can proceed separately. Reconsider a
common interface when two clients can derive existing results from
it without losing their respective witnesses.

## Compiler and language experiments

* [#1442](https://github.com/VladimirMarko/conaled/issues/1442) tests
  whether showing changed assignments beside residual goals helps
  authors retain the intended proof across binder depths.
* [#1443](https://github.com/VladimirMarko/conaled/issues/1443) asks
  an optimizer to transport source contributions through inlining and
  sharing or explain why only shared sensitivity survives.
* [#1444](https://github.com/VladimirMarko/conaled/issues/1444) tests
  whether one scaled multiplication rule can compile to both existing
  endpoints without runtime division. Compare emitted work and storage
  under the [compiler programme](compiler-programme.md).
