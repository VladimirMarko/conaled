# Native dependent pasting

[#804](https://github.com/VladimirMarko/conaled/issues/804) constructs dependent
associativity, mapped pasting and rebuilding comparisons in both native cubical
models. Request-level fulfillment remains with #806 and #807.

## Operations and consumers

The original model uses `SquareKit.Cubical.Presheaf`; the Cartesian model uses
`SquareKit.Cubical.Cartesian`. Corresponding files have the `Cartesian` prefix.
The models retain their own composition operations and lawful fillings.

| Interface | Result |
| --- | --- |
| `DependentPasting.composite` | Composes arbitrary supplied dependent sections over the chosen native base composite. |
| `DependentPasting.total_composite` | Identifies selected total concatenation with the path assembled from that dependent composite. |
| `DependentAssociativity.Sections.cell` | Constructs the dependent associator for arbitrary sections, over the actual chosen base associator, with four face computations. |
| `DependentMappedPasting.Sections.cell` | Compares mapped source composition with target composition over the chosen congruence-composition base square. |
| `RebuiltMappedComparison.nativeTopBody` | Compares actual mapped composition squares made with independently supplied source and target fillings. |
| `RebuiltDependentPasting` | Extracts the dependent rebuilding prism, identifies its independently constructed base prism, reconstructs the total prism and computes all six faces. |
| `RebuiltDependentPasting.Substitution` | Starts at the reindexed original dependent square and ends at the independently rebuilt substituted square. |
| `DependentSquareInput.cell` | Assembles a supplied base square and dependent section with their four boundary conditions, recovering both components. |
| `DependentFourCellPasting.square` | Constructs the dependent source-prefix, associator, naturality-suffix and inverse-associator paste. |
| `DependentFourCellPasting.Image` | Retains the complete mapped-image comparison, its six dependent faces and its independently constructed base comparison. |
| `NativePastingFaithfulness` | Reflects a third path between actual pasted outputs to a third path between their supplied second paths. |

[The original consumer](../../Examples/NativeDependentPasting.lean) and
[Cartesian consumer](../../Examples/CartesianNativeDependentPasting.lean)
assemble arbitrary supplied dependent source and naturality squares before using
the four-cell construction. Their `reconstruct` and `mapped_reconstruct` theorems
recover the entire native paste and mapped comparison from their components.
The input squares are the supplied source and naturality cells; neither input
is the final pasted square.

The [original higher control](../../Examples/NativeDependentPastingHigher.lean)
forgets marked cocycle identity data explicitly, then uses the native Stokes
observation to distinguish second paths. The
[Cartesian control](../../Examples/CartesianNativeDependentPastingHigher.lean)
uses the universe ua separator. Both pass their witnesses through the actual
four-cell paste and use `NativePastingFaithfulness.reflectPaste` to rule out
erasure. Nontrivial group loops alone are not the second-path argument.

## Exact comparisons and recoveries

The selected associator has direction

```text
p · (q · r)  →  (p · q) · r.
```

Its dependent component lies over that actual base square. The original proof
uses transport composition in the fixed-start path family. The Cartesian proof
compares actual composition squares, retaining variable graph caps. Preservation
of primitive fillings implies preservation of the whole selected associator;
Sigma first projection satisfies that premise by reduction.

Rebuilding changes both source and target composition fillers. The comparison
retains the resulting boundary paths, including the source and target rebuilding
comparisons, rather than assuming they are constant. Its first projection is
proved equal to the separately constructed base-only algorithm.
`base_independent` and `named_reconstruct` expose this identification. Repeating a
base filling does not imply that the selected base comparison is reflexive.

The four-cell mapped comparison relates the image of the whole source paste to
the paste of its four actual images. It does not substitute separately rebuilt
target associators for those images. `Image.cell_eq` identifies the complete
construction with `NativeFourCellPasting.imageComparison`;
`Image.baseComparison_eq` identifies its base with the actual base four-cell
comparison. `Image.start` and `Image.finish` retain the outer residual paths;
`Image.zero` and `Image.one` retain the two whole composite faces. The remaining
two faces retain the total endpoint sections.

`RelativeComparison.squareBody_ofSquareBody` and
`ofSquareBody_squareBody` give both square assembly recoveries.
`DependentSquareInput.first` and `second` recover the independent base and
dependent inputs. The higher-control argument retains both inverse laws of each
path-family equivalence it uses. None of these operations imposes sethood,
identity of independent fillers, a common cross-model path, or an assumed final
comparison. A further higher cell relating all substitution comparisons is not
part of this contract.

## Myers source correspondence

The [preserved request](../history/myers/conaled-requirements-2026-12-05.md)
refers to `f2ff5bece27786523d97863f225f0100f594c804`.
Checkpoint `myers-759.tar.gz` has SHA-256
`396fa41443becb9912e2a1987261333ae52cc4056751b46cdf49078abb70e1f5`.
Checkpoint `myers-852.tar.gz` has SHA-256
`fe578973ff60da6e578fa3bd43053879c0061709531b5ca160f19cfd548d0f94`.
The relevant source leads retain their formulas in the later checkpoint.

The admitted fragment consists of native contexts, families with supplied lawful
fillings, arbitrary family maps, paths, dependent sections with specified
endpoints, and supplied dependent squares with specified faces. A source
`CP.Path` is represented by `homogeneousPath`; a dependent `CP.PathP` by a section
of the family along its native base path. `DependentPasting.totalPath` assembles
the section into a total path and recovers its two components. For second paths,
`DependentSquareInput.cell` provides the corresponding assembly. The checked
four-cell consumers use these independent section inputs.

All native families here share the model's ambient universe `u`. The source
modules quantify over separate levels `a`, `b`, `c` and `d`; this correspondence
states the common-ambient-universe fragment and performs no implicit resizing.
The family map `m : E ⟶ reindex D (PiDomain.baseMap f)` represents the source
fiberwise map. Ordinary substitution is context reindexing; rebuilt substitution
supplies new lawful fillers explicitly.

| Source judgment | Native interpretation and target | Direction and hypotheses |
| --- | --- | --- |
| `DependentPathAssociativity.Along.associativity` | `DependentAssociativity.Sections.cell`, with `NativeAssociativity.square` as the chosen interpretation of the associator | Right-associated to left-associated dependent composition; arbitrary supplied sections and lawful base/fiber fillings. |
| `DependentPathMapPasting.BaseMap.first`, `second`, `before`, `after`, `cell` | The mapped section inputs and `DependentMappedPasting.Sections.cell` | Image of source composition to composition of images; arbitrary base and fiberwise maps, with independently supplied lawful source/target fillings. |
| `DependentPathMapPasting.BaseMap.total-cell`, `base-computation` | `DependentMappedPasting.reconstruct` and `first` | Recover the entire total square and its exact selected base correction. |
| `DependentPathMapPasting.FixedBase.cell`, `total-cell`, `base-computation` | `DependentMappedPasting.FixedBase.cell`, `totalCell`, `totalCell_body`, `base_computation` in both models | Mapped actual source composite to the actual target composite over the same base path, with arbitrary fiber map, supplied sections and independent lawful fillings. The four total-square faces and whole-body recovery retain the dependent component; the first projection is the reflexive square on the chosen base composite. |
| `DependentPathPastingNaturality.BaseMap` | The base-map construction with the source family reindexed from the target and the fiberwise map equal to identity | Retains the chosen congruence-composition base square and all dependent faces; no sethood or uniqueness premise. |
| `DependentTotalPathPasting.Paste` | `DependentPasting.totalPath`, its component recoveries, and `total_composite` | The native Sigma filling makes total concatenation equal to the assembled dependent composite. The equality supplies both comparison directions. |
| Supplied dependent source/naturality squares combined with the associator operations | `Examples.NativeDependentPasting` and `Examples.CartesianNativeDependentPasting` | Construct the four-cell paste and its full mapped-image comparison from the supplied sections and their boundaries. |

The Agda source uses the pinned `GL.assoc` and `GL.cong-∙∙-filler`. The native
interpretation uses each model's selected operations; it does not assert literal
equality with those Agda expressions or supply an interpretation of the entire
Agda language. The table identifies the source judgments, admitted inputs,
semantic operations and target claims. Global smooth/modal interpretation remains
separate work under #802 and #803.

The historical checkpoint ledger marks the associativity, map-pasting and
total-pasting modules accepted, but marks `DependentPathPastingNaturality`
pending. After checkpoint 857, the external agent reported a successful
standalone check of that module, with matching source captures and successful
native and wrapper exits in 3.078 seconds. The user relayed that result; it
resolves the outstanding check without changing the historical ledger. These
Lean proofs remain separate validation evidence. In particular, `DependentTotalPathPasting.Adjust` requires
base sethood and an already supplied total cell; it is not used to construct
any missing arbitrary dependent square here.

## Validation boundary

Existing #701 set-carrier and #688 selected group-nerve recovery/substitution
clients retain their original hypotheses. The new source-shaped and higher
controls are imported by `SquareApplications` and covered by the integrated
build and exhaustive axiom audit. Native Lean acceptance and the Myers Agda
consumer closure remain separate checks under #807.
