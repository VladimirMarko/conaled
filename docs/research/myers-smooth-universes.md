# Small families on smooth and cubical stages

[The model contract](myers-flat-contexts.md) asks for small displayed
families and a local universe. The first step is to represent the data
of a family with its chosen operations. Giving operations to the
generic decoding map, and then to the space of codes itself, requires
further constructions.

## Coding a display at a common level

A mixed stage consists of an object of SmoothOpenSite and a De Morgan
cube. [Mixed.presentation](../../SquareKit/Internal/Cubical/SmoothMixedCodes.lean)
identifies presheaves on the product with smooth diagrams of cubical
sets. A split family on a presheaf Γ is a functor on its category of
elements. Substitution acts by precomposition. Its total space uses
the actual dependent pairs of the split presheaf model.

A filled code at a stage is a split family over the representable
there with lawful composition on its display. A local code also
remembers the chosen patch and inverse. Restrict the family by
precomposition and pull its operations back on the resulting
cartesian square. The identity and composition laws for
[patching](../../SquareKit/Internal/Cubical/SmoothPullbackPatch.lean)
and composition give equalities of the entire restricted codes.

| Semantic operation | Checked construction |
|---|---|
| Code and substitute | `filledSystem` and `localSystem` use the shared representable classification system at level u. `System.code_reindex` and `System.code_reindex_comp` include both operations when present. |
| Decode the underlying family | `filledDecode` and `localDecode` use the same [projection decoder](../../SquareKit/Internal/PresheafFamilyClassification.lean). The code object is at u+1. `filledRecovery` and `localRecovery` are isomorphisms of the recovered level-u families with the originals. |
| Decode a display | [`universal_small`](../../SquareKit/Internal/Cubical/SmoothMixedDecoding.lean) bounds the generic decoding fibers by u. For any display between objects at u with the indicated structures, `filled_pullback` and `local_pullback` give actual pullbacks along its code after explicitly raising the display to u+1. |
| Compare supplied operations | `ofComposition` and `ofLocal` move the operations to the split presentation of the actual fibers. `recover_comp` and `recover_patch` move them back across the inverse comparison and recover the supplied choices. |

[The tree example](../../Examples/SmoothMixedCodes.lean) checks
the decoding square, its base at both empty patches, both recovered
operations and successive substitutions. Recovery of operations
here is across the split presentation. A decoding square for the
underlying map alone cannot identify independently chosen filling
or patch operations. Small families over larger bases also need a
comparison using just the fiber bound.

## Changing the level of the operations

Let π be a display at u. Raising π to max(u,v) permits parameters at
the larger level. Such a parameter need not itself be small. For any
of its elements use the mixed representable at that smooth stage and
cube, formed at level u. Its raise maps to the large parameter.
Restrict the box along this map, lower it, compose at u and evaluate
at the identity. Uniformity under mixed substitutions gives the
required natural map.

| Semantic operation | Checked construction |
|---|---|
| Composition on the raised display | [`Composition.up_lawful`](../../SquareKit/Internal/Cubical/SmoothRaiseComposition.lean) works for all larger parameters. `up_lower` recovers the small operation. `lower_up` recovers any lawful operation on the raised map, by its own uniformity. |
| Patching on the raised display | [`Patching.up` and `Patching.lower`](../../SquareKit/Internal/Cubical/SmoothRaisePatch.lean) act entrywise on descent data and keep the entire inverse path. Both composites compute by reflexivity. |
| Reindexing | For each operation [`lower_pull` and `up_pull`](../../SquareKit/Internal/Cubical/SmoothRaiseChange.lean) compare pullback along a small square with pullback along its raise. |

[One level higher](../../Examples/SmoothRaiseOperations.lean)
the tree projection recovers its chosen composition and the
empty-cover inverse at each interval argument. Distinct operations
remain distinct. Lowering here requires a raised **display**. It
does not by itself shrink an arbitrary family with small fibers.

## Small fibers over a larger context

For a base in `Type (u+1)`, an element determines a chart from a
raised representable. Restriction of a chart along a mixed arrow gives
the chart of the restricted element. `Charts.name_pre` extends this
calculation to every substitution from a raised small context.
`Charts.chartRecovery` identifies the decoded family by evaluating at
generic elements, including its action on arrows.

| Judgment | Admitted inputs | Construction | Checked comparison |
| --- | --- | --- | --- |
| Code formation in a larger context | A split family valued in `Type u` with chosen operations on its lifted display | Pull back along the chart, then lower the operations | `FilledOn.code_pre` and `LocalOn.code_pre` give equality of codes, including choices. Their `recovery` maps are family isomorphisms. |
| Classify a display | A map in `Ordinary.{u+1}` with `SmallFibers` at u and lawful composition, plus patching for local codes | Shrink its fiber functor once, then transfer operations along `shrink_square` | `filled_large` and `local_large` exhibit the given display as a pullback of the respective generic decoder. |

The example classifies the tree display of the identity on the local
code context at u = 0. Its fibers are small by tree closure. No
smallness assumption on the whole code context is needed. The choice
of representatives uses classical shrinking. The strict substitution
equations apply after that choice. Independently shrinking a pullback
may choose different representatives. Operations on the generic
decoders and on the code contexts still require construction.
