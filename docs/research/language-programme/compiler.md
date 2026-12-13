# Compiler challenge — can the author change the selection?

Build the named #356 client through to inspectable stack instructions. Keep its dependent derivation and quotation available alongside the executable. Make the first extension an author-defined choice of payload. This one change can expose a compiler that passes every current execution test while discarding the very data we want authors to control.

## What transfers

[FirstOrderCompiler](../../../FirstOrder.lean) already separates target operations from denotation laws. Its terms support variables, products, let bindings and typed primitives. [FirstOrderNaturality.naturality](../../../SquareKit/FirstOrderNaturality.lean) lifts preservation of terminal maps, projections, pairing and primitives to every term given map laws and target congruence for composition and pairing. Its `compile_sound` specialization derives the comparison from `Sound`. Authors supplying those laws can reuse the induction. The grammar still fixes the available types and binding forms.

Use the [stack target](../../../Applications/Stack/Machine.lean) with executable natural successor and doubling primitives. Its denotation reads a certified arrow's specification. To connect instructions to that specification use `compile_correct`, which also preserves every stack tail. The equation exposed by `compileSquare` forgets the tail. The additive backend in FirstOrder provides a useful rejection test. Doubling fits its scale operation. Successor at zero contradicts `eval_addMeaning_zero` under the ordinary natural encoding. Report this missing capability when choosing that target.

## A proposed bridge

Lower [target code](../../../Examples/DependentPairSharedCode.lean) structurally to first-order terms in one base variable. Represent indices by naturals and packets and observed seconds by ordinary pairs of naturals. Bind the computed successor once with `letE` and return it twice for the present constructor. Split can pass the pair through because [the observer](../../../Examples/DependentPairSharedModel.lean) retains both components.

Prove for every target code tree and environment that evaluation yields the encoding of `Code.run`, using identity on indices and `(k, y.val)` on packets. Derive the bound from this equality. Decode only valid pairs and prove recovery by finite-value extensionality. Compose with [compiled_image](../../../Examples/DependentPairSharedClient.lean) and stack correctness. Retain [substitution](../../../Examples/DependentPairSharedSubstitution.lean) before lowering and check both orders at input 2, yielding indices 6 and 7 respectively.

Retain the exact [quotation](../../../Examples/DependentPairSharedQuotation.lean) before optimization. Doubling a successor and taking two successors of a double agree on every natural but have distinct syntax. Compare resolved input against independent trees even here. Replay generated derivations and lowering evidence without search under the existing Lean audit. Identify parser fidelity and host execution separately.

## What would falsify generality?

In the current [five-rule grammar](../../../Examples/DependentPairSharedFragment.lean), every constructed packet has payload equal in value to its index. Even full packet equality on that image permits discarding the payload and recreating it. The existing wrong-zero test catches a different error.

Freeze the checker and stack compiler. Ask another author to introduce a second input selecting zero or the index in the same fiber, define its model and supply local preservation evidence. At index 6 demand both 0 and 6 in Fin 8. Reject a translation that duplicates the index. Record changes to grammar, typing, quotation and lowering separately. A required checker edit challenges extensibility. A fresh whole-program induction challenges proof reuse. Compare author effort against direct Lean, including setup.

This is source inspection at [3ed4e983](https://github.com/VladimirMarko/conaled/tree/3ed4e983a201d67075b5c2bd2e1cdbcd2e42f05f). I saw the shared brief, resource survey and earlier review handoffs. I read no sibling assessment. The bridge and separating tests are proposals. I ran no Lean checks or author trials.
