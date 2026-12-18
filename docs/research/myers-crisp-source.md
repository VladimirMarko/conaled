# Flat idempotence in a crisp context

This first [#803](https://github.com/VladimirMarko/conaled/issues/803)
consumer uses the [smooth cubical model](myers-smooth-model.md).
Source names refer to the [curated 876 archive](../history/myers/recovery.md)
under `src/Orbifolds`. The five selected files agree with 759 according
to the [source comparison](https://github.com/VladimirMarko/conaled/issues/806#issuecomment-7676796341).
The external checks and the limited Agda replay have their own scope.
The Lean construction uses classical choices in the external model.

## Judgments and interpretation

Fix a local display p over δK with u-small fibers in ambient u+1.
A valuation over σ from L to K and ρ from X to δL assigns crisp
variables maps from δL and ordinary variables maps from X, over the
indicated base. The [term language](../../SquareKit/Internal/Cubical/SmoothFlatSource.lean)
uses three types A, Flat A and Flat (Flat A). Variables in each zone
can have any of these types. Weakening precomposes with ρ. A box in
the ordinary zone factors through weakening a crisp box. Even a free
ordinary variable at Flat A cannot be the argument. Erasure retains
its zone and forgets weakening, so this test also covers hidden weakenings.

| Source | Admitted judgment | Lean result and direction |
|---|---|---|
| Crisp.agda | Box, counit, duplicate in these three types | `Expr.eval` gives maps over the base. `counit_box`, `counit_boxFlat` and `duplicate_box` compute on arbitrary crisp terms. `subst_id`, `subst_comp` and `eval_subst` compare simultaneous typed substitution with valuation. |
| CrispFlat.agda, CrispFlatInduction and CrispFlatComputation | A point square, classified motive and branch over the leaf | [`Crisp.present_arguments` and `specialize`](../../SquareKit/Internal/Cubical/SmoothCrispLine.lean) give maps into the fixed parameter spaces. `Application.value` identifies the section in decoder coordinates and `computation_eq` reads the separate computation line there. The two rules live at u+1. |
| crisp-duplicate-eta and its box path | At a crisp Flat variable compare duplicate of its ordinary value with its box | [`etaMotive` and `reflexivity`](../../SquareKit/Internal/Cubical/SmoothFlatDuplicate.lean) form the varying path and branch. `Flat.etaArguments` classifies them. `Expr.eta_ends` and `eta_box` read the path and its stronger semantic computation. No new source conversion follows. |
| duplicate-counit, counit-duplicate and flat-idempotent-equivalence | Ordinary outer match and the two inverse paths | `Flat.idempotence` extends the supplied inner path along outer leaves. `Flat.idempotent` gives the internal equivalence from Flat (Flat A) to Flat A representing counit, with duplicate as the inverse in the vertical comparison. `Expr.duplicateCounit_box` recovers the chosen inner path. The opposite recovery restricts to reflexivity. |

The [client](../../Examples/SmoothFlatSource.lean) first substitutes a
weakened box for the outer variable, then a box for the inner variable.
It checks the resulting recovery line and supplies a valuation over
the generic point without assuming a global element of A. All three
path operations commute with expression substitution and changes of both zones.
`Expr.eval_pre` handles a crisp map k and an ordinary map f over δk.
`change_twice` checks the outer recovery on the composite, keeping the fixed
presentation. Fresh classification need not preserve chosen fillers.

## Remaining source work

This fragment treats the path equations as interpreted judgments.
It does not yet present general dependent binders, type substitutions,
or arbitrary matches as syntax. The other Crisp.agda laws need flat-map.
CrispIdentityFromFlatPaths.agda needs uniform exchange, nested Code and
Family matches, recentering and transport with propositional computation.
CrispIdentity.agda needs encode and decode with both recoveries.
CrispFlatPathCoherence.agda needs the reconstructed comparison, its
counit and naturality, without identifying it with the input.
No BranchChart, ordinary inductive J or resizing is used. Ordinary
Code and Truth stay at u+1 and u+2. This gives no finite slice or
quotient comparison for #746 or #747 and no properness result for #724.
