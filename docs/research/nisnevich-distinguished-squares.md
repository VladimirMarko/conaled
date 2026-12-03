# Nisnevich distinguished squares and ordinary excision

[#784](https://github.com/VladimirMarko/conaled/issues/784) constructs distinguished
squares and ordinary sheaf excision on native schemes and the full smooth
finite-presentation site. It extends the residue-splitting topology of
[#780](https://github.com/VladimirMarko/conaled/issues/780). The quadratic example
uses a non-monomorphic étale leg; its excision proof checks the actual self-overlap.

## Geometric contract

[ReducedClosed](../../Applications/Geometry/Nisnevich/ReducedClosed.lean)
constructs the canonical reduced structure on any closed subset from its vanishing
ideal. Reducedness follows from the affine quotient cover. Maps from reduced
sources factor uniquely through this subscheme when their images lie in the
closed set. A reduced closed immersion with the same support is identified with
the canonical one, with the actual immersion equation.

[IsDistinguished](../../Applications/Geometry/Nisnevich/DistinguishedSquare.lean)
requires a cartesian square, an open immersion U→X, an étale V→X, and an invertible
projection Z×ₓV→Z for the canonical reduced complement Z of U. This condition is
stronger than the existence of a split residue point over each complement point.
The binary family is proved Nisnevich through the existing all-field lifting
criterion. No affine, Noetherian, dimension or quasi-compactness hypothesis is
added to the general scheme result.

Arbitrary base change constructs the map from the new reduced complement into
the original one. Its commuting equation transfers the complement-fiber
isomorphism by pullback pasting. Reduction is never assumed to commute with
arbitrary pullback. The module provides chosen geometric base changes, identity
and composition isomorphisms of entire squares, and transport through an actual
cartesian cube. The cube theorem derives the new square's cartesianness and
complement condition from its geometric side pullbacks.

## Self-overlap and sheaves

The diagonal V→V×ₓV and the pullback of U cover V×ₓV. Étaleness makes the diagonal
an open immersion. Over the complement, invertibility of Z×ₓV→Z makes two lifts
equal, so every field-valued point outside the open part factors through the
diagonal. This derives the second cover needed for descent.

[SheafExcision](../../SquareKit/SheafExcision.lean) proves the categorical gluing
argument once. It takes an actual self-overlap pullback, the diagonal and open
part with their structural equations, and the two covering-sieve facts. It
first proves self-compatibility of the section over V, then constructs the
universal pullback cone. The general lemma accepts explicitly constructed
pullbacks; a chosen-pullback specialization is also supplied.

[Scheme excision](../../Applications/Geometry/Nisnevich/Excision.lean) derives both
covers from distinguished-square geometry before invoking that argument. For
`A : Type uA` with `Category.{vA} A`, independently of the scheme universe, a native
`Presheaf.IsSheaf` gives the native conclusion `(sq.op.map F).IsPullback`. The
amalgamation has proved restriction and uniqueness laws. Arbitrary `Type w`
coefficients and degreewise simplicial sheaves specialize this result. Native
`MayerVietorisSquare` packaging carries its separate sheafification-universe
hypothesis; it does not constrain the core coefficient-category theorem.

[Smooth-site excision](../../Applications/Geometry/Nisnevich/SmoothExcision.lean)
uses the unchanged `SmoothSite S = smoothFP.Over ⊤ S`. Its self-overlap and open
part are actual objects constructed through #780's selective étale pullbacks.
No global geometric pullback instance or claim that every open subscheme is
finitely presented is used. The existing base-change functor supplies a
cartesian cube, hence preserves distinguished squares. Whole-square identity
and composition comparisons reuse `baseChangeId` and `baseChangeComp`.

## Checked applications and controls

[NisnevichSquares](../../Examples/NisnevichSquares.lean) identifies the quadratic
example's closed point at x=1 with the canonical reduced complement, then uses
its already constructed tensor-product fiber to establish the distinguished
condition. The two rational branches t=2 and t=−2 over x=4 prove that its étale
leg is not mono. The existing failure of a section on every nonempty Zariski
open is retained.

The same example consumes scheme and full smooth-site excision, and actual
Q→R→C one-stage and two-stage base changes. The comparison identifies entire
squares. Disconnected-base and empty-base specializations remain distinguished
and satisfy ordinary sheaf excision. The empty base is the spectrum of the zero
ring `ZMod 1`. A checked degreewise specialization uses the retained
`Motivic.Interval.Presheaf` presentation used by M0/M0K. It assumes degreewise
sheafhood and asserts no descent of ordinary Kan extension.

[SheafExcisionControl](../../Examples/SheafExcisionControl.lean) uses the native
jointly-surjective topology on types and its native representable Bool sheaf.
The square with empty U and two-point V over a point is cartesian and covering.
Its sections match on the empty cross-overlap, but the identity section of Bool
has no global glue. The mapped square is provably not a pullback, and its two
restrictions to the actual V self-overlap differ. Thus binary coverage and
cross-matching alone are insufficient. In the geometric theorem, the
complement-fiber isomorphism supplies the missing diagonal/open-overlap cover.
The control is a categorical descent example, not a scheme formalization.

Both example modules enter the normal aggregate. Focused compilation uses
`-EhasSorry` through the configured Lake build; statement and universe inspection
are retained in the implementation packet. Exact integrated build, exhaustive
proof audit and independent Standards/Spec review belong to the acceptance
record. No proof limits or axioms are added.

## Sources and remaining M1 work

The geometric definition and self-overlap argument follow
[Hoyois's Nisnevich notes, pp.2–3](https://hoyois.app.uni-regensburg.de/papers/nisnevich.pdf).
Its older finiteness conventions do not narrow the arbitrary-base family topology.
[Hoyois's 2016 comparison note](https://hoyois.app.uni-regensburg.de/papers/allagree.pdf)
provides the retained qcqs splitting-sequence target without a Noetherian or
dimension restriction. These sources were reread on 2026-12-03.

[#555](https://github.com/VladimirMarko/conaled/issues/555) still owns finite
splitting-sequence existence and equality with the square-generated topology
over qcqs bases. Arbitrary open covers remain necessary for the wider-base
presentation; finite binary squares alone do not generate the infinite-component
cover. No unrestricted site/refinement comparison is claimed here.

The full parent also retains higher mapping and correspondence semantics,
accessibility, homotopical Nisnevich/A¹ localization and mapping spaces, sphere
stabilization and mapping spectra, indexed and exceptional operations,
all-dimensional T/H coherence and ordinary recovery, the exact purity/duality/
Betti contracts, and independent author trials. The original separated
finite-type R/C geometry and arbitrary SH coefficients remain authoritative.
Ordinary excision does not discharge these higher obligations.
