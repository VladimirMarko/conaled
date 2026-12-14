# Typing computed images

Retain `Key`, `Item` and `Query`. The old equation inside each checked term lets us substitute into its raw syntax and normalize only the right endpoint. This works even when a projection occurs inside a later binder. The declaration fragment here uses `s`, `d`, `B` and `t`. The additional `C` and `u` in `Examples/DependentPairTheoryTransport.lean` need their own analysis.

## What is missing

`Query.specialize` in `Examples/NativeBitQueries.lean` transports a positive proof. Its typed arguments alone give no algorithm for finding the normal word or origin of each image. Also, `Key.map` and `Item.map` rely on `Action.restrict` to transport evaluation. Sending x to s(y) when y has color one gives 3, outside the source root tests. This single-root map still reflects equality of words by cancellation of their common innermost successor.

Use a table indexed by source names. Each entry pairs a checked source variable with a checked destination image of the same sort. The source witness is a variable key with that variable as its normal word, or a variable item with that variable as origin. Generate witnesses using `fresh`, `older` and weakening. Require this coverage explicitly for custom frames. Keep the existing typed substitution for the raw images.

A private Lean probe checked the following facts for arbitrary checked records using `prior_valid` and the definitions in `Examples/NativeBit{Colors,Limits,Keys,Items}.lean`.

- With all colors true every word has code at least 1. A key's law and value force the base variable of its word to read 1, by cancelling each operation from the numeric equality. A payload reads at least 2.
- An origin `some v` forces v to read at least 2. Origin `none` forces a successor word. Otherwise the fallback in `normal` applies t to the entire word of code k, forcing k = 2k + 1.

Hence looking up a normal form selects the correct sort even without induction on the history of its construction.

## Proposed action

1. For a root extension the author supplies a key. For a fiber B(x) the author supplies an item p. Compare its key's word with that of the already substituted x. On success use `Key.join`, `congrB` and `convertTerm` to supply the exact argument to `TypedSubstitution.extendSource` in `SquareKit/DependentTypedSubstitution.lean`. A failed comparison rejects this component by `Query.exact_check`. Name equality must be decidable in the destination.
2. Substitute in the original typing and equation using `substituteFullProjection false`. Rebuild the substituted right endpoint from the table by `step`, `double`, image lookup and `Item.chosen`, using `SquareKit/DependentDeclarationSubstitution.lean`. Chain its law onto the transported equation. For items, the transported equation gives membership of its right endpoint at the substituted key by soundness. Apply `Item.necessary` to infer word equality, then `convertLaw`. The private probe checked both endpoint reconstruction steps, including destination evaluation, given the transported typing, equation and checked right endpoint.
3. Under B(x), construct the destination binder from the substituted key. Rewrite by `Terms.subst_B` for `TypedSubstitution.lift`, weaken old images and use the fresh payload for the new name. This generates the destination colors independently. Arbitrary `Binder.choose` lacks such a recipe.
4. Compose by acting on images. Require exact `Form.subst` on all three requests, including the requested type. Derive identity and composition by `Form.subst_identity` and `Form.subst_comp`, then compare answers by `Query.exact_check`. For existing name actions use `as_rename`, `Query.map_form` and `Query.stable_iff`.

**Discriminating test.** In x : N, a : B(s x), b : B(fst (s x, a)), send x to s(y) and a to t(s y) under b. Equality of b and a at b's type must still fail. Then send b to t(s y). It must pass by conversion, with the requested type still literally B(fst (s (s y), t(s y))). Check sequential and composite forms against that expression.

I inspected revision `185462c7` independently from the shared brief, without seeing other assessments. The probe used existing Lean dependencies. The full action, test and composition above are proposals. This gives no decision procedure for arbitrary old syntax or general theory extensions under #288.
