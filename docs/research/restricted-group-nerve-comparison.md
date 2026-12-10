# Restricted group nerves and structure identity

The positive comparison for [#688](https://github.com/VladimirMarko/conaled/issues/688)
uses independently admitted group nerves in the original De Morgan and Cartesian
models. It compares the actual structure-path maps, retains complete supplied
equivalence witnesses and whole recovery homotopies, and commutes with
independently rebuilt substitution. At the canonical point context, a nontrivial group nerve has no constant-family
presentation, so this consumer exceeds the earlier constant-integer example.

## Domain and admissions

[GroupoidNerve](../../SquareKit/Internal/Cubical/GroupoidNerve.lean) constructs
original De Morgan group nerves from a group, with uniform filling for all
contexts, cofibrations and substitutions. Vertex potentials define the filler;
the proofs retain the supplied source and tube. The selected filler uses the
identity as its fallback potential. An arbitrary fallback also has a lawful
filling theorem.

The original and Cartesian small admissions are constructed separately. Their
restriction comparison identifies actual decoded group-system values and
arrows. For a nontrivial group, the Cartesian nerve at `GroupNerve.point` (the
restriction of the original terminal context) has no constant-family presentation:
its zero-dimensional values are subsingleton, while a one-dimensional arrow
retains an arbitrary group element.

A strict group automorphism induces maps in both models. The selected original
univalence decoder line is admitted using its unglue isomorphism and the admitted
target nerve. This admits the selected lines. The earlier obstruction to a lawful
Cartesian filling of the restricted universal decoder remains valid.

## Structured consumer

The selected structure-path, recovery and rebuilt-substitution consumers use
`G : Type` and `Γ Δ : Presheaf.Context.{0}`. Their codes target
`smallFamilyCodes.{0}` over raised contexts at level 1; `liftedDecode` raises the
decoded level-0 fibers with `ULift.{1}` to the native family interface. The
underlying group-nerve constructions and admissions are universe-polymorphic,
but these selected consumer theorems are stated at this level.

[RestrictedGroupNerveComparison](../../Examples/RestrictedGroupNerveComparison.lean)
uses the carrier description with a chosen point and a supplied preservation
loop. Its maps are the existing native structure-identity maps. Complete supplied
equivalence witnesses, including selected inverses and contractions, remain inputs.

`PointedRecordComparison` compares entire structured equivalence records under
restriction and the decoder isomorphism. `StructuredPathComparison` constructs
the path-family comparison through the original inverse, that record comparison
and the target forward map. Its forward comparison uses the actual original
left recovery. For commutative groups, the whole structured comparison to the
admitted classified line uses the derived Malcev construction and retains an
independently supplied target witness. The commutativity assumption belongs to
that structured comparison; the underlying nerve and its admissions use an
arbitrary group.

The integer-loop specialization uses the multiplicative presentation of the
additive integers. Negation sends the edge labelled 1 to the edge labelled -1,
and those edges are proved distinct. The pointed preservation loops also retain
their labels. These observations exercise both nonidentity automorphism and
supplied field data.

## Whole recovery coherence

[CartesianPathMapCoherence](../../SquareKit/Internal/Cubical/CartesianPathMapCoherence.lean)
proves that maps preserve the selected Cartesian path concatenation and reversal
up to whole native two-paths. Dependent path-family filling compares squares
with common boundary data. A constructed maximum square and homotopy-fiber
rectification prove the chosen-left recovery triangle.

The original-model proofs retain its selected concatenation and direct De Morgan
reversal. Projection of the chosen fiber concatenation uses the existing Sigma
concatenation theorem. A three-dimensional horn cancels equal outgoing edges of
a square. Applied to a recovery naturality square, this yields the other chosen
triangle through the native path-map equivalence. Both triangles specialize to
the generic structure-identity equivalence without a sethood assumption or a
caller-supplied coherence field.

[RestrictedGroupNerveRecovery](../../Examples/RestrictedGroupNerveRecovery.lean)
maps whole original two-paths through restriction. The
[whole-recovery consumers](../../Examples/RestrictedGroupNerveNaturality/Comparison/Recoveries.lean)
assemble both recovery comparisons: `selectedWholeLeft` retains the complete
left square, and `selectedWholeRight` gives the right higher path using the
actual selected triangles. `selectedLeft_bottom` and `selectedPsiBoundary`
identify, respectively, the target inverse applied to the forward comparison
and the Ψ mate boundary. The integer instances
retain negation and preservation label 1.

## Independently rebuilt substitution

[RestrictedGroupNerveNaturality](../../Examples/RestrictedGroupNerveNaturality.lean)
connects the code, decoder and complete-witness comparisons to the actual
structured paths in each model. `RecoveryCodeChange.sourceForwardComplete`
and `CartesianRecoveryCodeChange.targetForward` compare reindexed selected
paths with paths rebuilt from the substituted data. Neither asks the caller to
supply a compatibility proof between the selected fillers or equivalence records.

The forward, cross-model substitution and whole-recovery results require only
`Group G`. `SelectedPsiSubstitution.comparisonComplete` combines the forward
results into native
naturality of the cross-model comparison for an arbitrary substitution and full
supplied equivalence witness. `integerShiftComplete` specializes it to translation
by 1 on the integer context. `canonicalIntegerShift` supplies the complete witness
from the negation isomorphism, and `shift_nonidentity` establishes that the context
substitution changes an observable integer. The native preservation loops retain
their labels under both independently rebuilt routes.

## Presented overlap and limits

`Examples.NativeStructureRecovery.modelComparison` and `modelComparison_recovery`
retain the proved common-host comparison for law-bearing specifications on
constant carriers `ULift.{1} X` over `Γ : Context.{1}`. The group-nerve result
supplies no new identification of Ψ with that comparison. Such an identification
would require a presentation and comparison of the maps. For the nontrivial
nerve at `GroupNerve.point`, `no_constant` rules out the required constant-family
presentation.

The comparison here has the stated group-nerve domain and the commutativity
assumption where the Malcev construction is used. Independently selected paths
are compared by native higher paths, without an assertion of host equality.
The results do not compare arbitrary native objects or admit the obstructed
restricted universal decoder. Whole recovery comparisons and independently
rebuilt substitution are established separately; no naturality claim for the
recovery two-cells themselves is needed or asserted.

The [reusable native structure-map interfaces](native-structure-naturality.md)
extract the complete pointed-endomorphism naturality proofs from the group
construction dependencies. The selected group substitution and whole recoveries
remain consumers under the hypotheses recorded here.
