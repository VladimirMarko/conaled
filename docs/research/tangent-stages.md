# A tangent category on smooth algebra stages

There is an external tangent category containing the functors of points
of the presented targets. Here is the argument for
[Garner, Definition 1](https://arxiv.org/pdf/1704.08386#page=3).
[Stage calculations](../../Applications/Orbifolds/TangentStages.lean)
check the equations before applying a space.
[Exact spaces](../../Applications/Orbifolds/TangentTests.lean) checks the
two tests, natural operations and both additions. The argument below
assembles them without a bundled Lean definition of tangent category.

Use smooth algebras with small carriers and all smooth homomorphisms.
A space is a covariant set-valued functor F. A test has a small family
of legs X → Yᵢ with equations between postcomposites of legs. Require
the legs to identify the underlying set of X bijectively with the
matching tuples. Take the **full** subcategory preserving every such
test. This sufficient condition includes more tests than the two shapes
below. No minimality is asserted.

Representables pass. Solve pointwise, then use joint injectivity of the
legs to check every smooth operation. On finite presentation codes
this gives the original representable sheaf by
[restriction](../../Examples/TangentStages.lean). The larger domain
allows square-zero planes directly. The argument neither extends every
smooth sheaf to that domain nor identifies all natural maps after
restriction. The [smooth-site calculation](probe-limits.md) is separate.

## Operations and limits

Write D R for dual numbers and Wₙ R for R with n square-zero directions
whose pairwise products vanish. Both preserve tests by solving
independently in the base and each coefficient. Hence precomposition
gives endofunctors T and Tₙ. The algebra maps p, e, m, l, c are residue,
inclusion, sum of directions, insertion in the mixed coefficient,
and transposition. Their naturality in R gives maps of spaces after
application of F. Naturality in F follows by evaluating the naturality
of a map of spaces on these algebra maps, as in `induce`.

For (i), use legs from Wₙ R to R and to each D R, requiring the
residues to equal the given point. This includes n = 0. The matching
tuple determines precisely the base and n coefficients. For (vii) use
the leg w below. Both tests remain exact after applying D any number
of times to the diagram, then F. This covers iterated tangent targets.
Applying T repeatedly to the cones themselves simply evaluates the
original tests at Dᵏ R.

For either cone, every matching family of natural maps from P gives
a solution at each element of each P(R). Its two transports along a
stage map agree on every leg by naturality, hence agree by uniqueness.
The lemma `natural_filler` implements this argument in both
`power_family` and `vertical_family`. Fullness gives the same universal property
inside the selected category.

## Equations

Apply F to each of the following diagrams at R. Functoriality preserves
the equations, and the legs determine every induced pair by uniqueness.

* (ii–iii) The maps e and m preserve the displayed base by projection.
  The zero, exchange and two bracketings are checked by `unit`, `comm`
  and `assoc` on D, W₂ and W₃. The other unit follows by commutativity.
  The pair maps have the required projections by `fan_col`.
* (iv) The lift over zero has the specified base and preserves zero
  and addition by `lift_p`, `lift_e` and `lift_m`.
* (v) T(p) at R uses residue at D R. The other projection uses D of
  residue at R. Likewise T(m) uses m at D R, while m on TF uses D of
  m at R. The comparison from W₂(D R) to D(W₂ R) has flip on both
  columns by `interchange_col`. The projection, zero and addition
  squares are `flip_p`, `flip_e` and `interchange_addition`.
* (vi) The involution, fixed lift, iterated lift, braid and exchange
  are `flip_flip`, `fixed_lift`, `coassoc`, `yang_baxter` and
  `exchange_lift`.
* (vii) Pair the lift of the first column with D of zero applied to
  the second. Apply m at D R. By `w_apply`, the result on (x,a,b)
  is ((x,0),(b,a)). Equality of T(p) and zero at the common base says
  exactly that the second entry of the first pair vanishes. Read b
  and a from the second pair to obtain the unique preimage.

The [line controls](../../Examples/VerticalFamilies.lean) distinguish
the projections and detect the loss of a mixed coefficient. The
[cubic](../../Examples/TangentStages.lean) sends mixed coefficient w
at x with velocities u,v to 3x²w + 6xuv. At x = u = v = 1 and w = 0
the output is 6. This calculation uses twice the actual tangent
functor. It gives no internal or higher tangent structure.
