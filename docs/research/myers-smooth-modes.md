# Smooth context actions before localization

This is the raw adjunction step of the [two-zone contract](myers-flat-contexts.md)
for [#802](https://github.com/VladimirMarko/conaled/issues/802). Use the full
[open site](../../SquareKit/SmoothOpenTopology.lean) and the existing finite
[De Morgan cubes](../../SquareKit/Internal/Cubical/Dimensions.lean).
At every Lean universe u the crisp contexts B are cubical sets valued in
Type u. The ordinary contexts P are smooth presheaves valued in B.
Both context categories live in Type (u+1). Products index over the
small hom sets of the smooth site. This step uses no size assumption on
a universe classifying families.

## Checked correspondence

In [SmoothModes](../../SquareKit/Internal/Cubical/SmoothModes.lean) the
names of the two geometric morphisms refer to their inverse images.
Each includes an adjunction with the two triangle laws and preservation
of finite limits. Both use the very same Γ by `common_restriction`.

| Required context operation | Maps and laws |
|---|---|
| Move a crisp context into P | `constantMode` gives δ ⊣ Γ. The unit is identity. At X the counit restricts along the unique X → point by `constant_counit`. This uses freeness on zero generators. |
| Take points, retaining all cube degrees | `pointMode` gives Γ ⊣ ∇. Each projection of the unit is restriction along that point by `unit_projection`. The counit is evaluation at the identity. `recoverCodiscrete` supplies its inverse with both composites by uniqueness of endomorphisms of the point. |
| Interpret families over a changed context | For either h use [onSlices](../../SquareKit/Internal/GeometricSlice.lean). The right adjoint pulls the direct image back along the unit. For Γ ⊣ ∇, `displayedPoints` identifies maps into that pullback with maps into the point product over the specified restriction of the base. |
| Substitute a context map σ | [pullbackPost](../../SquareKit/Internal/GeometricMixedChange.lean) compares the left actions. For the right actions [directChange](../../SquareKit/Internal/GeometricDirectChange.lean) conjugates the commuting square of postcomposition with σ and application of the left functor. `directChange_transpose` determines its action on arbitrary transposes. |
| Compare with the existing site point | `codiscreteComparison` identifies ∇ with the skyscraper functor by uniqueness of the right adjoint. `codiscrete_isSheaf` gives ordinary sheaf descent in the category of cubical sets. |

The [controls](../../Examples/SmoothModes.lean) transport a proper
two-member principal cover and an empty cover along the inclusion of
topologies. The proper sieve contains every real point. Over the zero
algebra ∇K is terminal for every K, whereas δ of constant cubical Booleans
fails ordinary descent. A terminal Boolean object would equate the constant
true map and identity, which disagree on false at cube zero.

## Dependent cubical filling for ∇

At a stage U in the opposite site, take a cubical parameter a into A(U).
A term of the [point family](../../SquareKit/Internal/Cubical/SmoothPointFilling.lean)
has, for each p from U to the point in the opposite site, a term of Z
over a followed by A(p). Here Z is an arbitrary cubical family over ΓA.
Pairing with the corresponding base and forming the product gives a map
to ∇(total Z)(U). Its projection is a followed by the unit. Conversely,
project that map at p and take its dependent component.

| Check | Lean result |
|---|---|
| Compare both ways, keeping the entire dependent section | `compareStage`, with projection formula `compareStage_coord` |
| Substitute arbitrary cubical parameters and restrict along arbitrary smooth arrows | `compareStage_reindex` and `compareStage_restrict` |
| Keep the cap, tube and uniformity of the chosen filler, including smooth restriction | `atPointsFilling_lawful` and `fill_restrictPoints` |
| Recover the selected operation over a constant base at the point | `atPointsFilling_injective_at_point` |

The [external product](../../SquareKit/Internal/Cubical/IndexedProduct.lean)
uses an index in Type 0 and fibers in Type u. Repeated or omitted indices
are allowed. Selection commutes with filling because each output component
uses just its own projected box. For a nonempty constant product, fill a
diagonal box and project at any one index to recover the original filler.

The [order-two group example](../../Examples/SmoothPointFilling.lean) reads
the edge of a filled empty box on the De Morgan group nerve. Identity and
the other group element give distinct lawful choices, still distinguished
at the real point. At the zero algebra, the index is empty and the two
lifted operations agree. These are comparisons of chosen fillers before
localization. They do not prove the higher loop control for Flat.

## Remaining obligations

The comparison for each σ still needs explicit identity and composition
coherence across mode words. Assemble the stage comparisons into the global
displayed interpretation and check the other mode actions. Check the mixed
infinitesimal arrow and scalar client there. Ordinary sheaf descent alone
cannot discharge coherent sieve descent. The indexed local replacement,
generic small families, universe lifts, uniform Flat–Path equivalence
and higher control in the contract remain open. No source interpretation
or Agda result follows from this step.

Reproduce the focused check with `direnv exec . lake build Examples.SmoothPointFilling Examples.SmoothModes`
using Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
Run `direnv exec . python3 scripts/check-candidate.py SHA` for the
integrated build and exhaustive audit at the candidate commit.
