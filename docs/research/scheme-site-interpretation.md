# Ordinary schemes in the sheaf language

The projective-line client interprets the supported higher-order expression
`λ x. (f x, f (f x))` in sheaves over a scheme base. At the chart-exchange
involution, its body is the graph `(σ x, x)`. The graph is recovered as a
geometric morphism, and its associated display and fiberwise involution are
recovered through effective descent. The construction works over every
commutative ring; nontriviality of the ring is needed for the negative controls
and nonaffineness.

## Site and recovery

[SchemeSite.lean](../../Applications/AlgebraicGeometry/SchemeSite.lean) uses the
big Zariski topology on `Over S`, transported to `ULiftHom.{u+1} (Over S)` for
`S : Scheme.{u}`. Objects and homs then inhabit `Type (u+1)`, as do the sheaf
values. This matches the existing equal-universe `SheafifiedYoneda` API without
changing its clients or lowering the scheme category's object universe.
`OrdinarySchemeSite` proves subcanonicity, full faithfulness, finite-limit
preservation, and comparison of represented sheaves with sheafified Yoneda.
Its product comparison recovers relative products over `S`.

The small Zariski site of one scheme has open subsets as objects and is useful
for sheaves on that fixed space. Here varying schemes over `S` must be objects,
so the big site supplies the endpoint recovery required by the client. The
fully faithful embedding recovers all morphisms between its represented
endpoints. It does not supply a representing scheme for an arbitrary sheaf.
An alternative would generalize `SheafifiedYoneda` to separate object, hom and
value universes; the coherent `ULiftHom` transport suffices here and keeps that
larger generic change separate. An affine test site would reduce the test
objects and connect directly to ring calculations, but would require a proved
comparison of its topology and restricted Yoneda with the chosen big site.
A `Proj` route would connect directly to graded algebra; it would require
identifying its standard charts and comparing its construction with this
pushout. Neither comparison is assumed by the present client.

## Ordinary projective line

[ProjectiveLine.lean](../../Applications/AlgebraicGeometry/ProjectiveLine.lean)
constructs a pushout of two copies of `Spec R[X]`, with overlap
`Spec R[T,T⁻¹]`. One overlap arrow uses the polynomial inclusion and the other
uses Laurent inversion. Both are open immersions; the file proves the actual
intersection pullback, jointly covering chart family, structural map to
`Spec R`, and chart-exchange involution by the pushout universal property.

[ProjectiveLineAlgebra.lean](../../Applications/AlgebraicGeometry/ProjectiveLineAlgebra.lean)
proves that polynomials agreeing after Laurent inversion are equal constants.
The coefficient proof uses neither a field nor a domain hypothesis.
[ProjectiveLineFunctions.lean](../../Applications/AlgebraicGeometry/ProjectiveLineFunctions.lean)
uses this intersection calculation to factor maps to affine schemes uniquely
through `Spec R`, and constructs the structural isomorphism
`R ≅ Γ(P¹_R, O)`. The zero and infinity sections are distinct over a nonzero
ring, but induce the same global-section map. Mathlib's `ext_of_isAffine`
therefore rules out affineness. The same calculation proves the incompatible
control: the two chart coordinates cannot be restrictions of a global map to
the affine line.

The arbitrary-ring proof extends the field example in the Stacks Project's
[gluing schemes section](https://stacks.math.columbia.edu/tag/01JA).
[Fibre products of schemes](https://stacks.math.columbia.edu/tag/01JO) supplies
the universal-property context for the chart intersection. The open-piece
gluing construction is covered by the preceding gluing section. No identification with a
separately defined `Proj` construction is asserted here.

## Interpretation and gluing

[SheafCompiler.lean](../../SquareKit/SheafCompiler.lean) adapts `SheafFunction`
to the terminal, product and closed interfaces of `AmbientCompiler`. Its
beta/eta proofs give the shared closed laws. The open iteration body and its
lambda use the existing supported source fragment and admitted-source proofs.
Restriction and substitution use the shared interpretation theorems delivered
with the ambient compiler, rather than a second syntax or interpreter.

[ProjectiveLineLanguage.lean](../../Applications/AlgebraicGeometry/ProjectiveLineLanguage.lean)
defines each local swap section as the opposite chart. It applies the sheaf
condition to obtain a unique amalgamation, then compares that amalgamation
with the independently constructed pushout swap. The interpreted graph agrees
with the geometric graph through the proved product comparison and is
recovered by full faithfulness. Its restriction theorem covers every site
arrow; its chart and Laurent-overlap equations identify the concrete local
maps. The source substitution theorem retains arbitrary supported substituted
contexts. The interpreted lambda has a separate evaluation comparison.

The [Stacks sheaf condition](https://stacks.math.columbia.edu/tag/00WO)
explains the distinction used here: a compatible family of sections of an
already specified sheaf has a unique amalgamation. This assertion alone
neither constructs descent of objects nor establishes representability.

## Slice functions, dependent products and object descent

[ProjectiveLineDependent.lean](../../Applications/AlgebraicGeometry/ProjectiveLineDependent.lean)
fixes `Γ = h(P¹_R)` and `E = Γ × Γ`, displayed by the second projection
`p : E → Γ`. The fiberwise map `(y,x) ↦ (σ y,x)` is an endomorphism of this
display. Applying it to the diagonal section gives the graph section. The
`SheafSliceFunction` curry/evaluation equation is instantiated at this map.

For `SheafDependentProduct`, the named family is `Y = Γ × E → E` and the
parameter is `X = id Γ`. Its section on `p*X` is
`(y,x) ↦ (σ y,(y,x))`; `piParameterIso` and `piSection_value` make this formula
explicit. The file curries that section, proves evaluation, and applies the
native projection comparison. It constructs the pullback square for every
`c : U → Γ`, then specializes base-change curry and evaluation to both charts
and to the actual Laurent intersection. This is a constant-fiber family over
a nonterminal display, not a claim that all dependent families are constant.

The existing `SheafDisplayFamilyDescent.overEquivalence` is applied to the
represented chart cover. The independently defined display and its fiberwise
map supply local objects and maps. Their transition is stated over the actual
Laurent overlap, including the map compatibility equation. The inverse
recovers the display up to the unit isomorphism and recovers the map under
that isomorphism. Nonidentity survives recovery. These are effective descent
claims for sheaf displays, not scheme representability claims.

## Native representability inventory and remaining obligations

The pinned Mathlib revision is
`56a005855ea17e0b0958f73ec801ae140b0a1679`. Its
`Mathlib/AlgebraicGeometry/Sites/Representability.lean` already provides
`LocalRepresentability.glueData`, `yonedaIsoSheaf`, `representableBy` and
`isRepresentable`. Their input is a sheaf on the big scheme Zariski site with
values in `Type u`, an index type in `Type u`, schemes `X i`, maps from their
Yoneda presheaves to the sheaf, relatively representable open-immersion
hypotheses on those maps, and local surjectivity of their coproduct map.
The construction derives the overlap gluing data from that atlas.

Those hypotheses are additional algebraic data. Applying the native theorem
to a new object in our `Type (u+1)` sheaf category requires suitable universe
and slice transport, as well as the atlas and local-surjectivity proof. The
ordinary function sheaf, slice exponential and dependent product constructed
here are not asserted representable. Broader scheme descent must likewise
establish the appropriate geometric descent hypotheses. Generic changes to
these interfaces belong with #666 and #647; the source interpretation reuses
#739, and the chart/descent APIs reuse the existing sheaf work including #732.

The ordinary projective-line construction can support comparison with #736,
but does not discharge its monoid geometry or base-extension obligations.
It provides a concrete ordinary-scheme client for #36 and #8 without claiming
motivic constructions from #572.

## Checked discriminators

[Examples/ProjectiveLine.lean](../../Examples/ProjectiveLine.lean) retains
nonaffineness over the integers and `ZMod 4`, the nonzero square-zero element
of `ZMod 4`, nonidentity of swap and the recovered map in characteristic two,
and source-lambda evaluation and descent recovery examples. The public
application entrypoint imports these examples so the integrated build and
proof audit include the entire dependency chain.
