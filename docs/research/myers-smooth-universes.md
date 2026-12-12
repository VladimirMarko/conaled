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
