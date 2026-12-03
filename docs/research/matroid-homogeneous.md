# Homogeneous Plücker charts and positive presentations

The six normalized rank-two, four-label charts now identify with the degree-zero
parts of the actual homogeneous localizations. The full localization retains a
unit scale. An independently generated positive order on the shared
multiplicative presentation carrier gives the corresponding ordered-blue charts
and localizations, with comparison maps and independent ring-route compatibility.

This completes the remaining algebraic constructions requested by #778. It does
not construct the global generalized Grassmannian or classify families over
arbitrary ordered-blue bases. Those obligations remain with #738 under #743.
The earlier [presentations](matroid-presentations.md),
[overlaps](matroid-chart-overlap.md), [integral rings](matroid-chart-ring.md), and
[field recovery](matroid-chart-field.md) remain the inputs to this construction.

## Laurent monomial bands

`Applications.Matroid.Coefficients.LaurentBand` constructs `Carrier A` as the
multiplicative congruence quotient of `A × Multiplicative ℤ`. Two representatives
are equal exactly when their coefficients agree and either that coefficient is
zero or their exponents agree. In particular, every zero monomial is the same
zero. Products of nonzero coefficients may vanish; neither cancellation nor
nontriviality is assumed.

A finite multiset is null precisely when the coefficient multiset in each degree
is null in `A`. Off-degree terms contribute zero, and repeated terms retain their
multiplicity. `null_of_fibers` reassembles finite null fibers by addition. It does
not cancel a common subsum or invoke fusion. The resulting band has:

- coefficient extraction and extensionality;
- homogeneous null reflection and the expected negative operation;
- a constant inclusion and an invertible Laurent variable;
- `homEquiv : Hom (Carrier A) B ≃ Hom A B × Bˣ`, with both inverse laws and
  target naturality, for independently universe-polymorphic bands;
- coefficient change preserving exponents, including maps killing coefficients.

The distinction between substitution-closed null ideals and fusion ideals, and
the extra denominator multiplier in localization, follow the conventions of
[Baker–Jin–Lorscheid v2, Definitions 1.9 and 1.21](https://arxiv.org/html/2402.09612v2).
The retained nonfusion counterexample remains non-null after homogeneous Laurent
embedding.

## Grading before normalization

`PluckerHomogeneous.Algebra` is the six-generator signed-free presentation with
only the quadric relation. Its coaction sends each generator `p_i` to
`p_i T`. The quadric is a null multiset of three degree-two terms.
`IsHomogeneous n x` means that this coaction equals `x T^n`; the definition makes
no reference to a normalized chart.

`homogeneous_exists` proves that every coefficient has a nonnegative degree.
`homogeneous_mul`, `homogeneous_negative`, and `homogeneous_disjoint` prove the
multiplicative and sign laws and disjointness away from zero. Zero belongs to
all degrees. `null_components_iff` proves both directions of coefficientwise
null decomposition. Its reverse direction uses the counit evaluating the
Laurent variable at one. These are actual grading properties, beyond a map
recording only multiplicities or possible degrees.

`PluckerLocalization` uses the existing pointed multiplicative localization and
its band null structure for `H[p_j⁻¹]`. The localized coaction is constructed by
the localization universal property. `localization_homogeneous` proves its
compatibility with the original grading. The localized grades are exhaustive
in `ℤ`, disjoint away from zero, and satisfy `localized_null_components_iff`.

`laurentEquiv` constructs mutually inverse band maps

```text
H[p_j⁻¹] ≃ L(C_j)
p_i       ↦ q_i T
q_i       ↦ p_i / p_j
T         ↦ p_j
```

The comparison then proves that the previously defined degree-zero piece is
exactly the image of the ratio map. `DegreeZero j` is the coaction-defined
submonoid with inherited zero and nullity. `degreeZeroEquiv`, `toDegreeZero`,
`fromDegreeZero`, their inverse laws, and `degreeZero_null_iff` give the actual
band identification and null reflection. No definition declares the normalized
image to be degree zero. This is the algebraic degree-zero chart construction
used in [Baker–Jin–Lorscheid v2, §2.4.3](https://arxiv.org/html/2402.09612v2#S2.SS4.SSS3).

`localizedHomEquiv` classifies maps from the full localization as
`Chart j B × Bˣ`, naturally in all band maps. Thus the full localization is not
identified with the normalized chart. At the loop point over `ℚ`, scales one
and two have identical normalized coordinates and different images of `p_j`.
The separation theorem requires distinct units; it makes no false separation
claim for the trivial band.

## Shared carrier and independent positive order

`PositivePresentation` reuses the multiplicative congruence quotient of the
existing presentation. It does not assume an independent carrier construction.
Its `Generated` predicate is a separate inductive closure of images of source
null sums and the specified relations, using empty sums, insertion/removal of
zero, addition, and scaling. No fusion constructor is present.

Soundness into the descended quotient supplies uniqueness of partners; images
of source opposite pairs supply their existence. This proves the independent
closure is a band null relation. Completeness then uses the null kernel of the
independent projection and minimality of the original generated ideal.
Substitution is accounted for by equality in the shared quotient carrier.
This argument also covers collapsed carriers and coefficient-killing maps.

The native `OrderedBlueprint` is built from free pointed formal sums and the
independently generated null-increment order. `order_minimal` proves the order
is generated by the original null relations and the specified presentation
relations under the positive order rules. `homEquiv` proves actual lift,
uniqueness, and naturality into native ordered blueprints with
`UniqueWeakInverses`. Source, target coefficient, and target ambient universes
are independent. The chart specialization identifies this Hom set with the
independently specified normalized chart in the target's extracted band.

`toPositive` and `fromPositive` are actual coefficient and ambient-semiring
maps with both inverse laws. `generated_iff` and `order_iff` give null and order
reflection. These comparisons are derived from the independent order; the
presentation is not defined to be the positive embedding of `C_j`.

`PositiveLocalization` builds the localized free-ambient order from actual
common-denominator null numerators and proves its native ordered-blue universal
property. The generic presentation comparison extends in both directions,
reflects order, and does not cancel denominators. Specializations cover the
normalized chart overlaps and the homogeneous localizations. The positive
homogeneous degree-zero embedding has coefficient image characterized by the
prior coaction grading. The independent positive chart is isomorphic to this
degree-zero object, with the same ratio formula.

The target restriction and the comparison's scope are explicit. These algebraic
results do not establish a family classification over every ordered-blue base.
In particular, they do not replace the invertible-sheaf and gluing obligations
of the broader [matroid moduli programme](https://arxiv.org/html/1809.03542v2).

## Independent ring routes

`PositivePresentation.ringEquiv` compares the independent blueprint
order-equation ring quotient with the band null-equation ring quotient, with
source-generator compatibility. `localizedRingEquiv` supplies the analogous
localized comparison, and `ringLocalizationEquiv` commutes with localization
after imposing the null equations.

For all six charts, `PositivePluckerHomogeneous.chartRingEquiv` composes that
comparison with the existing independently presented integral quadric ring.
`chartRingEquiv_coordinate` identifies every generator. Chart 12 further
identifies with the polynomial ring on four variables through
`chart12FourRingEquiv`. The earlier elimination formula for coordinate 34 is
retained. The overlap and homogeneous localization comparisons have their own
ring-generator formulas.

## Checked consumers and validation

`Examples.MatroidHomogeneous` uses the public constructions for:

- zero-divisor products over `ZMod 4`, coefficient killing modulo two, and
  trivial Laurent coefficients;
- the retained nonfusion separating multiset;
- every chart's degree-zero ratio and null-reflection formulas;
- loop-point scales one and two and a trivial full-localization target;
- rational parameters two and three through degree-zero evaluation and the
  existing alternating-coordinate/field recovery;
- the positive support quotient `q34 = 0`, deriving the actual carrier equation
  `q13*q24 = q14*q23`;
- integral nonunit coordinates and their support-changing mod-two images;
- a genuine positive overlap observed through the retained one-half transition,
  a noncancellative overlap target, and positive localization at zero;
- the homogeneous positive degree-zero image and integral ring generators.

The entrypoint imports this consumer, which imports all new modules. Focused
validation uses `lake build Examples.MatroidHomogeneous`. Exact-candidate
integrated build, exhaustive proof audit, and independent Standards and Spec
review are recorded with the implementation acceptance packet. There are no
new axioms, admissions, or numerical proof-resource increases.

## Remaining owner scope

The remaining #738 work includes band-valued structure sheaves, affine recovery,
gluing, invertible modules and tensor-square relations, a universal global family
and its representation theorem, finite ranks and labelled grounds beyond this
quadric, rank-zero/empty-ground/empty-base boundaries, natural ordinary and
Krasner recovery, and claimed geometric base extension. Higher-rank support
claims retain their precise strong/weak/perfect-idyll hypotheses. Universal
pastures, foundations, and elementwise rescaling remain distinct from projective
scalar quotient and family isomorphism. This algebraic milestone closes none of
those obligations.
