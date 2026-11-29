# Native homwise prestackification

Issue [#731](https://github.com/VladimirMarko/conaled/issues/731) constructs
`SquareKit.HomwisePrestackification.prestackify` and its strong `unit`.
It preserves objects and sheafifies native slice hom presheaves. The output is
a prestack, and precomposition with the actual unit is an equivalence of the
full strong-transformation/modification categories into every prestack target.

## Assumptions and imports

The general construction uses:

```lean
C : Type u
[Category.{v} C]
J : GrothendieckTopology C
F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r, w}
[∀ X : C, HasSheafify (J.over X) (Type r)]
[∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)]
```

The hom universe `r` is independent of `u`, `v` and the fiber-object universe
`w`. The last two assumptions are genuine existence/locality assumptions at
that universe. Mathlib supplies them at `r = max u v`; the checked universe
application instantiates the complete construction without additional premises.
No resizing theorem or pullbacks on `C` are assumed.

The category-valued construction and its reflection do not need groupoids.
When each input fiber's actual category has `IsGroupoid`, the corrected actual
category has `IsGroupoid` too. Targets in the universal property are native
pseudofunctors into the same `Cat.{r,w}`, with native `IsPrestack J`.

Import `SquareKit.HomwisePrestackification` for the general construction and
object-descent boundary. Import
`SquareKit.HomwisePrestackification.ArrowRecovery` for the #729 application.
`Examples.HomwisePrestackification` is included in `SquareApplications`.

## Native interface inventory

The implementation uses Mathlib at commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`, with Lean 4.35.0.

| Interface | Role |
|---|---|
| `Pseudofunctor`, `LocallyDiscrete.mkPseudofunctor` | Input and constructed output, including weak restriction coherence |
| `Pseudofunctor.StrongTrans` | Actual unit, extension and already-prestack recovery |
| `StrongTrans.Modification`, native hom categories | All modification components and their naturality |
| `Pseudofunctor.presheafHom` | Hom presheaf on the original slice |
| `presheafHomObjHomEquiv` | Fiber arrows versus terminal hom sections, including identity constraints |
| `overMapCompPresheafHomIso` | Native restriction of slice homs |
| `Pseudofunctor.IsPrestack` | Derived output property and target hypothesis |
| `Bicategory.precomp`, `postcomp` | Actual universal-property functors |
| `toSheafify`, `sheafifyLift`, finite-product structure | Arrow correction and unique extension |
| `IsStack`, `toDescentData` | Remaining original-site effective object descent |

Relevant Mathlib sources are `Sites/Descent/IsPrestack.lean`,
`Sites/Descent/IsStack.lean`, `Sites/Sheafification.lean`,
`Sites/LocallyBijective.lean`, `Sites/Over.lean`, and the native bicategory
natural-transformation/modification modules.

## Construction and public results

### Fibers and restriction

`homSheaf J F M N` sheafifies the native hom presheaf. `Fiber J F X` has the
original objects, wrapped to distinguish the corrected category instance.
`toObj_ofObj` and `ofObj_toObj` prove the object correspondence.

Internally, sheafification transports the presheaf enrichment. The explicit
`sheafId`, `sheafComp` and `sheafInv` maps expose the operations.
`sheafId_unit`, `sheafComp_unit` and `sheafInv_unit` connect them to the input.
The public native unit satisfies `unitHom_id`, `unitHom_comp` and `unitHom_inv`.
Inverse laws are derived using local representatives and separatedness.

`restrictionIso` compares reindexed hom sheaves. Its construction uses a
continuous/cocontinuous slice functor and local bijectivity, rather than right
Kan extension. `restriction_id_map` and `restriction_comp_map` hold for every
corrected arrow. Their natural isomorphisms assemble `prestackify`; applying
the unit functors to the input coherence proves its coherence.

`homComparison` identifies the sheafified input hom with the **actual native**
hom presheaf of `prestackify`. `homComparison_unit` identifies the actual
strong unit's slice map with the sheafification unit under that comparison.
Native `IsPrestack` and local injectivity/surjectivity follow. They are not
supplied construction fields.

### Full reflection

For `α : F ⟶ T` with `T.IsPrestack J`:

- `sliceMap α` retains the native restriction comparisons.
- `liftHom` is its unique extension into the target hom sheaf.
- `extensionComponent` and `extension` construct the extended functors and
  strong transformation.
- `extensionRecovery : unit J F ≫ extension J α ≅ α` recovers the actual input
  transformation with identity object components.

`liftModification` lifts every modification between restricted
transformations. Its components are the given components on the corresponding
original objects. Naturality on all corrected arrows follows from equality of
slice-presheaf maps, using local surjectivity of the unit and target
separatedness. The proof does not assume global surjectivity of unit maps.
`precomp_liftModification` recovers the original modification.

`universalEquivalence` uses full faithfulness and essential surjectivity of
actual precomposition:

```lean
(prestackify J F ⟶ T) ≌ (F ⟶ T)
```

`universalEquivalence_functor` states its actual forward functor.
The inverse is Mathlib's chosen inverse of this fully faithful, essentially
surjective functor. `extension` also provides an explicit extension of each
input transformation.

`postcompositionSquare` is the native associator square.
`extensionSquare` transports it to the inverse equivalences;
`extensionSquare_spec` records compatibility with the counits. These are
natural isomorphisms of the full categories, so their naturality includes all
modifications.

### Already-prestack recovery

`recoveredHomEquiv` uses the actual sheafification unit.
`alreadyPrestackEquivalence` has `unitFunctor` as forward functor.
`recovery` is a native strong transformation, with
`recoveryUnit` and `recoveryCounit` recovering both composites by full native
modification isomorphisms. Restriction coherence is retained.

## #729 recovery

`GroupPresheaf.input` turns a small group presheaf into a native one-object
groupoid pseudofunctor. `homIso` identifies its actual native slice homs with
the restricted underlying presheaf. A sheaf-valued group presheaf therefore
gives a prestack.

A locally bijective group-presheaf map into such a target induces
`completionEquivalence` on corrected fibers, whose actual-unit equation is
`completionEquivalence_unit`. This is specialized to:

- raw constant groups and `LocallyConstantGroup.unit`;
- `ArrowSheafification.normalized` and its actual inclusion into locally
  constant functions.

`ArrowRecovery.rawComparison` and `normalizedComparison` are native strong
transformations. Their fiber equivalences retain every locally constant label.
`raw_represented_unit` and `normalized_represented_unit` identify the general
unit with #729's actual represented units. The completed-unit equations then
connect them to the existing regular-bundle completion.

`rawLabelEquiv` and `normalizedLabelEquiv` recover all automorphisms.
The composition equations use the native `SingleObj` convention:
the label of `f ≫ g` is `label g * label f`.
Both label restriction equations hold for arbitrary corrected arrows.
The completed-injectivity theorems show that subsequent represented completion
retains every corrected automorphism. `rawUniversal` and `normalizedUniversal`
retain the full modification-valued universal property.

The older #729 modules and clients are reused without alteration. Their
locally constant sheaves, local-bijective unit proofs, label functors, and
regular-completion faithfulness supply the application data.

## Checked applications and statement review

All retained cases are in `Examples/HomwisePrestackification.lean`.

| Independently intended consequence | Connection to public construction |
|---|---|
| Standard universe assumptions are inhabited | Complete `prestackify`, `IsPrestack`, actual `IsGroupoid` and `universalEquivalence` at `r = max u v` |
| A weak action can have nonidentity restriction coherence | Central normalized `ZMod 2` cocycle; `corrected_compositor_nonidentity` uses the actual unit |
| Arrow order must survive | Noncommuting `Perm (Fin 3)` arrows and `corrected_noncommuting` |
| A nonidentity modification must survive | `recovered_modification_nonidentity` and `modification_recovery` through the full equivalence |
| Empty-open labels may be identified | `raw_empty_identifies` and `raw_unit_not_faithful` on the original opens site |
| A joint-cover arrow may be genuinely new | `newArrow_restricts` and `newArrow_not_original`, through normalized label recovery |
| Arrow correction does not add the empty-cover object | `empty_corrected_not_stack` for the actual constructed output |
| Joint-cover objects can still lack a global object | A native partial-object pseudofunctor, its actual corrected descent datum, and `joint_corrected_not_stack` |

The weak-action compositor is derived from `c(a,b)=ab`; its cocycle law is a
ring identity, not an assumed pseudofunctor law. Its fiber group includes both
noncommuting arrows and a central involution. The nonidentity modification is
constructed and proved nonidentity before applying reflection.

The joint-object counterexample has one object on each proper open and no
object on the whole two-point space. The two singleton opens genuinely cover
the whole space. Mapping their input descent datum by the actual unit gives a
corrected descent datum, while object preservation prevents a global object.
The separate empty-cover counterexample is on the same opens site.

The initial probes exposed construction obligations rather than supplying
acceptance assumptions. Statement review checked actual category instances,
the terminal identity constraints, full modification types, the forward
functor, the independent universe premises, and operations on arbitrary
corrected arrows.

## Original-site handoff to #732 / #708

`descentFullyFaithful` applies to every original covering family, including
empty and jointly covering families. `descent_isEquivalence_iff` reduces
effective descent for such a family to essential surjectivity.
`isStack_iff_effective` states the exact remaining obligation on the original
covering sieves.

The next owner can consume `prestackify J F`, its strong `unit`, and its
derived prestack/groupoid instances. The missing step is effective object
descent on `J`. A singleton-only replacement topology would not discharge this
obligation; the checked counterexamples retain the empty and joint covers.
No arbitrary higher-stackification conclusion is asserted.

## Design and validation

The [design synthesis](homwise-prestackification-design/synthesis.md) records
the three independent assessment lenses and the evidence behind the chosen
construction and consumer.

Focused local builds of the public construction, recovery modules and retained
examples pass with `warningAsError` and Lake's `-EhasSorry`. They compile the
native claims and their checked uses. The repository's exact-candidate
integrated build and exhaustive axiom audit remain the acceptance check,
followed by independent Standards and Spec review. Those receipts belong to
the external whole-task review record, pinned to the candidate SHA.
