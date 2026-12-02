# Finite null coefficients and labelled Krasner recovery

This is an implementation checkpoint for [#737](https://github.com/VladimirMarko/conaled/issues/737), following the [framework comparison](f1-framework-comparison.md). It supplies coefficient laws, Grassmann–Plücker coordinates, derived native support, the full strong Krasner equivalence with labelled finite matroids, and separating examples. It does **not** yet supply arbitrary-rank field/subspace equivalence, generalized circuit cryptomorphisms or ordered-blueprint comparison. Those remain required work in #737.

## Implemented contracts

[Coefficients](../../Applications/Matroid/Coefficients.lean) stores one predicate on multisets. Zero insertion does not affect nullity; multiplicity remains observable. `NullFamily` expresses the same relation on a finite indexed family and has a reindexing theorem. `Band` adds null-sum addition, scalar closure and unique additive partners. Its negative operation and laws are derived. `Idyll` is the band capability on a commutative group with zero, so it retains the same predicate. `Tract` requires unit scaling and the unique partner of one, without additive closure. Epsilon, its nonzero property and square, singleton rejection and the existence of a second nonzero term in a null family are proved.

Coefficient `Hom` preserves zero, one, multiplication and finite null sums. Identity, composition and associativity are checked. Maps between the field-like carriers reflect zero; tract maps preserve epsilon. The ring instance uses evaluation to zero, and field coefficients use that same null predicate. [Krasner](../../Applications/Matroid/Krasner.lean) declares a sum null exactly when its number of nonzero terms differs from one. The canonical support map from every tract is a proved coefficient map. `PairNull` supplies a second null relation on the two-element carrier: only zero or two nonzero terms are null. It satisfies the tract laws and provably fails the band laws.

[Grassmann–Plücker coordinates](../../Applications/Matroid/GrassmannPlucker.lean) use ordered tuples on a fixed ground type. Repeated-label vanishing is separate from the swap law, so it is not lost in characteristic two. Strong relations use all signed deletion/insertion sums; weak relations additionally require basis exchange and restrict the GP tests to the three-term index condition. Rank zero has no positive-rank relations. The rank bound follows from a nonzero injective tuple.

Coefficient change preserves strong and weak GP laws and has identity/composition laws. Ground-equivalence relabelling preserves coordinates and strong relations; raw relabelling has identity/composition and coefficient-map compatibility. Rank transport exposes its tuple evaluation law. Global-unit scaling preserves both GP predicates. Independent label rescaling is a separate operation with identity/composition and strong-GP preservation. The strong projective object is a quotient by one global unit, with coefficient-change laws and a rank-zero subsingleton theorem. The weak projective type is defined, but its full quotient-level transport API remains to be built.

`PluckerCoordinates.Strong.exchange` derives basis exchange at tract strength in every rank. The resulting `BasisPresentation` constructs the native matroid and exposes its exact bases and independence. This descends through global scalar equivalence; coefficient change preserves the resulting native object. `LabelledStrongMatroid` packages a finite actual ground subset of an arbitrary ambient type and its rank outside the quotient. Its native map embeds that ground, with exact ground equality and a `FiniteMatroid` result. It does not turn ambient elements outside the ground into loops.

The native `KrasnerRecovery.mem_exchange_inter_iff` identifies a fundamental circuit/cocircuit intersection exactly with the distinguished element and simultaneous basis-exchange indices. `simultaneous_exchange` derives the existence of another index from the native circuit/cocircuit non-singleton theorem. `coordinates` now constructs Krasner tuples from any native finite matroid: a tuple has value one exactly when its range is a basis. Basis cardinality proves repeated-label vanishing. `strong_of_native_bases` proves all GP relations. For injective outer tuples it uses simultaneous exchange; for repeated outer tuples it proves that deleting either duplicate leaves the same range. Neither case assumes a recovery equivalence.

`KrasnerRecovery.labelledEquiv` is the proved equivalence between `LabelledStrongMatroid Krasner α` and the existing `FiniteMatroid α`. The construction uses the actual native ground subtype, including empty grounds, loops and parallel elements. Both inverse laws are proved. Injectivity recovers the ground, the rank index and the projective coordinates from native support. Native equality yields the public ground/base/independence/circuit/rank/closure preservation laws. Existing basis, independence and closure presentations round-trip through the equivalence. The primitive `CircuitEliminationPresentation` and `SubmodularRankPresentation` APIs have explicit checked round trips, as do the older `CircuitPresentation` and `RankPresentation` adapters. This theorem concerns strong Krasner objects; a weak-object equivalence and weak/strong coincidence theorem are not yet supplied.

Labelled coefficient change now has identity, composition, exact ground/rank and native-support laws. `support_eq_recovery` identifies coefficient erasure with the inverse of the native equivalence on the same labels. Krasner is fixed in `Type`, avoiding an irrelevant universe parameter in closed recovery examples.

[Field coordinates](../../Applications/Matroid/FieldRepresentation.lean) construct rank-two coordinates from actual two-column determinants over any field and prove all their strong GP relations. No realization witness or final equivalence is assumed. Rank-one and rank-zero strong constructors also work at tract strength.

## Checked applications

[MatroidCoefficients](../../Examples/MatroidCoefficients.lean) uses these public constructors and laws:

- Two rational four-column configurations with parameters two and three give strong rank-two coordinates. Their coefficient images are equal, but their global-unit projective classes are unequal. Hence projective coefficient erasure is not injective.
- Rank-one rational coordinates `(1,1)` and `(1,2)` are related by label rescaling and are not global scalar multiples.
- The retained three-column configuration gives strong rational coordinates and strong Krasner coordinates through the coefficient map.
- An ambient four-label fixture has ground `{0,1,2}`, a proved loop at `2`, singleton nonloop bases at `0` and `1`, and `3` outside the recovered ground. The two-element circuit `{0,1}` certifies the named parallel nonloops. All these observations survive the native-to-Krasner recovery.
- Empty-ground rank-zero objects exist; rank-zero projective objects on a nonempty ground are unique. Recovery checks include an empty native matroid, every all-loop matroid on a subset of three labels, and full-rank free matroids with exact independence. The retained native U₂,₃ also recovers its independent pair and dependent triple.
- Direct `singleCircuit` elimination data retains its prescribed circuit after recovery; direct `uniformRank` submodular data retains every truncated-cardinality rank value. These use the primitive inputs without assuming a native realization.
- The nonadditive tract control uses the public primitive laws and rejects an unintended band instance.

These examples use the public constructors and recovery equivalence. They do not replace the remaining field and generalized-circuit theorems.

## Sources and conventions

The coefficient primitives follow [Baker–Jin–Lorscheid v2, §§1.1–1.2](https://arxiv.org/html/2402.09612v2). The tract and GP contracts follow [Baker–Bowler, *Matroids over Partial Hyperstructures*, v2, §1.1 and §3.5](https://arxiv.org/html/1709.09707v2), alongside the required [hyperfield v5 reference, §3.4](https://arxiv.org/html/1601.01204v5). The local rank-zero branch extends the sources' positive-rank presentation explicitly.

The full circuit work must use the tract paper's primitive weak/strong predicates and unit-saturated pushforward. The older hyperfield paper's displayed pushforward set allows zero scalars in Lemma 4.5 (printed page 19) and Corollary 4.8 (page 20), despite its nonzero-circuit axiom. The tract paper's Lemma 3.39 explicitly uses target units. No general circuit interface has been transcribed at this checkpoint.

Global projective scaling and label rescaling remain different. The eventual field target is rank-r subspaces of the labelled coordinate space. Pinned Mathlib's `Module.Grassmannian` records quotient rank; a comparison must prove the appropriate dimension or annihilator conversion. Field-map compatibility requires scalar extension, not the bare pointwise image.

## Remaining parent scope

The five substantive #737 components remain owned here:

| Component | Remaining work |
|---|---|
| Coefficients and GP transport | General repeated-tuple zero/two-term reduction without additive closure; finish weak quotient and labelled relabelling/transport and all quotient-level rescaling/compatibility laws; retain characteristic-two and rank-three controls. |
| Labelled Krasner recovery | The strong equivalence, both inverse laws and standard-constructor/observable compatibility are proved. Finish weak/strong coincidence and the weak quotient equivalence, and extend the remaining relabelling/transport API consistently with this result. |
| Field recovery | Arbitrary-rank maximal minors, normalized chart reconstruction of every minor, chart independence, dimension and both inverse laws with rank-r subspaces. Prove scalar-extension compatibility and the row-space/column-kernel comparison. |
| Generalized circuits | Exact primitive weak/strong predicates, support construction, GP/circuit cryptomorphisms, fundamental ratios and unit-saturated coefficient change. Include rank-zero and empty/full-rank boundaries. |
| Coefficient comparison | Pointed formal-sum comparison; positive ordered-blueprint embedding/extraction, Hom equivalence, null/GP reflection and round trip; ring recovery and natural ring-route comparison; retain additive versus fusion distinctions and the initial-tract control. |

The explicitly permitted sign/oriented and tropical/valuated successors also retain their full model, correspondence and pushforward obligations. Sign nullity must admit the all-zero relation for a nonzero loop-containing Plücker vector. Tropical work must fix multiplicative-max versus additive-min conventions. Neither successor is discharged by the present coefficient records. Scheme geometry is not a prerequisite for any of this algebraic work.

## Validation boundary

The checkpoint receives focused Lean builds of its public example module and dependencies, with no resource-limit increases. The aggregate public entrypoint imports the examples. The implementation handoff records the exact snapshot and focused results. Integrated build/proof audit and independent Standards/Spec review remain required before incremental integration; no parent completion is claimed by this report.
