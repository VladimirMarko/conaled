# Where model construction can be shared

Assessment for [#852](https://github.com/VladimirMarko/conaled/issues/852).
The [comparison base](https://github.com/VladimirMarko/conaled/tree/bbd8afe91a5675937dd7ad9653396e652b6eab2a)
pins the existing clients linked below. The accompanying
[sum pilot](sum-recovery.md) supplies the new tests. The last column
separates what authors can replay with current proofs from suggestions
for a frontend. None of the suggested searches was run.

| Layer and checked client | Given and derived | Boundary or negative case | Share | Automate |
|---|---|---|---|---|
| [Families and comprehension](../../Examples/NestedSetting.lean) | In [TypeFormers](../../SquareKit/Internal/Cubical/TypeFormers.lean), `sigma_reindex` substitutes along σ in the first presheaf family and along `liftSub A σ` in the second, carrying the generic first argument. In `sigmaIntro_reindex` both components compute by substitution along σ. Both laws hold by reflexivity. As a separate control, a first setting, a second over the extension and a selected payload give reindexing in the changed context. [Settings](../../experiments/interpretations/Settings.lean) interprets both tests and checks the payload. | A fixed second setting misses the first branch. Host substitution still implements binding. | Reuse projection, pairing and lifted substitution. | Replay the lifted map given the first setting. Show the changed target. |
| [Representable coding](../../Examples/NonCubicalClassification.lean) | The natural decoder comparison is an isomorphism. [Replay](../../experiments/interpretations/Replay.lean) uses its forward map in a nonidentity restriction square and checks the composite code. | Multiplication acts on fiber elements. Matching cardinalities cannot prove naturality. [Two Boolean tags](../../Examples/NonUnivalentUniverse.lean) decode to equivalent units without a path. | Reuse naturality and the representable code law. | Infer the two substitutions from a typed composite. Do not infer univalence. |
| [Classification and recovery](sum-recovery.md) | An existing code and two input squares recover the base and total maps and selected operations at a composite. | A new independently chosen code need not equal the old one. Missing patching leaves a filled result. | Keep the two native comparisons and mixed precomposition. | Generate the pasted square and report each missing input. |
| [Universe change](../../Examples/SmoothWideClassification.lean) | Small level-zero fibers over level-two parameters admit a chosen code whose map, composition and patch survive another base change. | A lift supplies no smallness proof for an arbitrary large fiber. | Share the wide comparison under explicit bounds. | Infer level instantiations after the bound is supplied. Expose the bound when it fails. |
| [Constructor closure](../../Examples/SmoothConstructorCode.lean) | Classifying the inputs gives the generic context map. Vertical pasting handles sums. Products need a section-space comparison. | Pasting the sum square cannot establish the product universal property. | Reuse the last code step. Keep the two closure proofs separate. | Select the proven rule from a chosen constructor. Defer inferring closure for new syntax. |
| [Composition of preservation](../../SquareKit/Internal/Cubical/NativePreservationComposition.lean) | Two preservation terms and lawful filling on the final carrier compose within the description grammar. Apply the second at the first image. | Forwards compose as f then h. The reverse order is k then g. Reversing that prescription breaks the intermediate type. | Reuse the binary law for its grammar. | Expand it when both maps and the final filling are known. No evidence for automatic discovery on unfamiliar grammars. |
| [Filling](../../Examples/SharedSigmaFilling.lean) | Two lawful fillers supply the sequential sum algorithm. The Cartesian test uses a variable cap and a proper inhabited face. | [Whole sections](../../experiments/interpretations/Replay.lean) can agree at both ends and differ inside. [#688](restricted-group-nerve-comparison.md) admits chosen lines while the restricted universal decoder lacks lawful Cartesian filling. | Reuse sequential dependencies within the native models. Retain different cap and stage data. | Replay selection. Reject a request for a whole filler from only a far end. |
| [Modal change of base](../../SquareKit/Internal/Cubical/SmoothCrispLift.lean) | A commuting square and lawful target composition give a lift at the point. Transposition, counit naturality and raw evaluation give both triangles. | Existence supplies no stability theorem for independent choices. [Point induction](../../SquareKit/Internal/Cubical/SmoothPointInduction.lean) extends a dependent term at a tree by lifting the patch and then the inverse path. Neither the overlap equations nor the covering hypothesis below supplies these lifts. | Share the adjunction manipulations. | Retain explicit transposition. Defer a discovery claim to [#853](https://github.com/VladimirMarko/conaled/issues/853). |
| [Localization](../../Examples/SmoothLocalization.lean) and [descent](../../SquareKit/SplitSheafCechTransition.lean) | Unit evidence supplies a principal lift. On a split display, descent data alone give transition pullback, diagonal identity and composition before evaluation in each of three categories. | The dual infinitesimal is not a unit. The [non-cover](../../Examples/SheafDisplayDescent.lean) lacks faithfulness. Effectiveness still needs covering evidence. | Share the universal lift and the three arrow equations separately. | Infer overlap arrows and instantiate the equations. Require explicit invertibility and topology hypotheses. |
| [Geometry](../../SquareKit/FiniteQuotientIntegral.lean) | For finite free sheets the disjoint sum and full group orders yield equality of normalized orbit measures. [Disk area](../../Applications/Orbifold/QuotientArea.lean) adds invariant density data. | An ineffective group changes the weight despite identical orbits. A point of positive counting mass can have zero smooth area. | Share pushforward calculations. Keep compatibility of densities and principal actions explicit. | Defer choosing measures or cutoffs. Require the distinct presentations in [#866](https://github.com/VladimirMarko/conaled/issues/866). |

## Priorities from checked comparisons

1. **Reuse the existing local code operation.** The [pilot](sum-recovery.md#cost-and-decision)
   replaces component transport and record equality by two projections.
   The direct and helper proofs have the same conclusion. Keep both
   native proofs short. The timings include type checking but do not
   justify a performance ranking.
2. **Keep the common descent proof.** Previously each client repeated
   three applications of the descent laws. All three now apply the
   same three theorems without extra caller hypotheses. Evaluation still
   has to respect arbitrary family maps, equivariance and anchors.
   The direct smooth quotient consumer keeps its existing dependencies.
3. **Expose inspectable derivations.** The [language trial](author-defined-interpretations.md)
   records preparation, repeated calls, error repair and kernel-related
   costs. It found a useful fold for generated expressions and a shorter
   direct proof for a known action. Require a visible decision about
   selected operations. Keep the author free to replace the expansion.

For the remaining rows the evidence is statement and caller inspection.
There is no paired timing or independent author trial there. Prefer
specific failures to a global tactic. The [diagnostic probes](dependent-elaboration-cases.md)
show that matching can exhaust the budget before motive checking, and
that fixing a stale index is different from increasing transparency.
Neither finding justifies changing project defaults.

Keep [#862](https://github.com/VladimirMarko/conaled/issues/862) separate.
Strict substitution in the split examples does not test the cost of
strictifying an actually weak presentation or recovering its chosen
operations. A useful next test must supply that weak client and the
comprehension and representability hypotheses it uses.
