# Composable edits and two independent scales

[Study #1445](https://github.com/VladimirMarko/conaled/issues/1445).
A displacement t u has two pieces of data. At zero scale the
displacement vanishes while the direction u may still be observed.
This is precisely the case where a graph of endpoints forgets a tangent.

## What the arrows carry

Follow [Bertram, §§1–3](https://arxiv.org/pdf/1503.04623#page=4) on
whole real normed spaces. [Edit.Space](../../Applications/AD/EditGroupoid.lean)
uses Mathlib's action category. At a fixed real t the arrow labelled
u from x ends at x + t u. Identity has label zero, composition adds
labels and the inverse negates the label. Objects correspond to points
by the action category's object equivalence and the one-field wrapper
`Point`.

* For t nonzero the unique arrow between x and y has label (y−x)/t.
  This gives the pair groupoid on points. Uniqueness forces the
  identity and composition at each pair of endpoints.
* For t zero all arrows are loops. At each point the labels of the
  loops form the original additive group. Every pair of loops is
  composable there.

The [update equation](../../Applications/Incremental/Core.lean) maps
each arrow to one with the right endpoints. `regular_iff` proves that
this arrow assignment preserves identities and composition precisely
when the emitted changes obey zero and the sequential sum law.
[Regular composition](../../Applications/Incremental/Regular.lean)
requires neither subtraction nor cancellation. Inverses are extra.
With an increment-only [retained counter](../../Examples/IndependentScale.lean)
no natural edit undoes a unit increment. Keep the category of forward
steps there. The groupoid calculation assumes total vector updates,
and gives no cache validity or work guarantee.

For a certified differentiable map f take its [secant](../../Applications/AD/Secant.lean)
d at every real scale. This gives functors preserving identity maps
and composition. Sending the label u at scale st to s u at scale t
defines another functor, even for s = 0. Its naturality square is

    d(t,x,s u) = s d(st,x,u).

This rescaling comparison adds an observation to the first-order
calculation. The family of action groupoids suffices here. We have
not constructed a Lie groupoid, Bertram's full double category, or a
sheaf on the scale parameter.

## Which continuity?

[The first-order comparison](derivatives-programme.md) determines the
zero-scale value by convergence at each fixed x,u. This is weaker than
continuity of the difference factorizer in all its arguments.
[wave](../../Examples/DiscontinuousSlope.lean) is x² sin(1/x) away from
zero and zero at zero. The derivative there is zero by the bound |x|
on the quotient. At x = 1/(2πn) for positive integers n the derivative
is −1. Thus even restricting the scale to zero and the direction to
one disproves joint continuity at (0,0,1).

[Rectangle.joint](../../Applications/AD/Rectangle.lean) proves joint
continuity of the first difference at zero scale for smooth maps.
Strict differentiability controls the linearization error between two
moving endpoints uniformly. When t ≠ 0, cancel |t| from the estimate
and bound the direction norm near u. At t = 0 use continuity of the
derivative applied to the moving direction. Smoothness is a sufficient
hypothesis chosen to support iteration as well.

## The rectangle

Take the difference of (x,u) ↦ d(s,x,u) at scale t along (v,w).
At nonzero scales [corners](../../Applications/AD/Rectangle.lean)
computes

    ( f(x + s u + t v + st w) − f(x + t v)
      − f(x + s u) + f(x) ) / (st).

Here division means scalar multiplication by the inverse. Exchange
(s,u) with (t,v). Both nonzero scales use the same four corners.
For one zero, differentiating the ordinary quotient gives the
difference of tangent evaluations. For both zero, the existing
[twice lifted tangent](../../Applications/AD/SecondOrder.lean) gives
D²f(x)[v,u] + Df(x)w. Symmetry of the second derivative proves the
last case of the flip. The two separate limit theorems justify both
successive orders of taking scales to zero. They do not assert a
simultaneous two-scale limit.

For smooth scalar operations on finite real tuples, `probe` identifies
this last value with the [double dual coefficient](mixed-partitions.md).
For multiplication at (1,2), use directions (1,0), (0,1) and mixed input
(1,0). The coefficient is 1 + 2 = 3. At scales 2 and 3 the rectangle
gives 6. For the exponential at x with all directions one the zero-scale
answer is exp(x) + exp(x).

The [failed vertical test](../../Examples/ScaledChange.lean) instead
fixed both scales equal and asked a change of direction alone to
recover the original difference at a shifted base. Exchange of two
independent directions never demands that equality. Retain the explicit
scale parameters for second-order comparisons and the smaller ordinary
secant interface for single updates.
