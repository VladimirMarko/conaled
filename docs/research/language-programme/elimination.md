# Can an author add a proof instruction without extending the theory?

[Experiment #904](https://github.com/VladimirMarko/conaled/issues/904)
gives an author one instruction for two successive typed substitutions.
The source context, intermediate context and destination can all differ.
Each argument still needs a typing derivation. The author saves the
intermediate judgment and its wiring. No proof search is implied.

## What survives expansion

Fix an object rule table R on the existing dependent judgments, an
assumption family H and a judgment j. The
[extended rules](../../../SquareKit/DependentDoubleSubstitution.lean)
keep every old rule and add one label. Its first group of premises is
the source, a well-formed intermediate context and a typed component
for each source variable. Its second group justifies the destination
context and the second substitution. Supply the missing source of the
second step by the conclusion of the first.

1. `expansion` records this recipe as a local certificate. The
   [branch theory map](../../../SquareKit/DependentBranchTheoryMaps.lean)
   traverses arbitrary trees, including nested uses inside arguments.
   `expand_graft` says filling open premises before expansion gives
   exactly the tree obtained by filling them with expanded proofs
   afterwards. Distinct occurrences retain their indices.
2. [Administrative erasure](../../../SquareKit/DependentAdministrativeProofs.lean)
   requires local substitution laws for R and a way to reindex each
   assumption in H. `eliminate_graft` needs these conditions only for
   the final family. Both sides erase **after** all holes have been
   filled. We do not assume arbitrary reindexing choices commute with
   grafting in the object theory.
3. `conservative` equates inhabitation for every j under those conditions.
   `eliminate_embed` recovers every old proof exactly. Different extended
   proofs can have the same erasure. There is no inverse law on those trees.

The [client](../../../Examples/DoubleSubstitution.lean) uses the projection
presentation without eta, its existing substitution laws, and no remaining open
proof assumptions. `filled` starts with a separate hole for each premise,
including the repeated context. Expanding this template first and filling
it afterwards still yields the original two-step proof. A free term
variable remains in the object context.
`recover_selected_tree` obtains precisely the old two-step native derivation.
`selected` checks native compilation, the actual substituted term against
the executable quotation, and execution in the composed environment for
every input. At input 2 the answer has index 6 and selected value 6.
Selecting 0 in that same fiber fails. The executable interpretation covers
the [shared fragment](../../../Examples/DependentPairSharedClient.lean).
It need not interpret every native derivation.

## A genuine extension and a trust boundary

Try admitting the term variable itself as a type in the one-variable
context. `old_formation` inspects the original rules. Weakening can
rename an existing variable, but the premise would already have to form
that variable as a type. No other rule introduces one. `no_discharge`
therefore rules out eliminating the new assumption into the old closed
theory. Retaining it as an open premise would answer a different question.

Replay with `lake build Examples.DoubleSubstitution` and pass this to
`lake env lean --stdin` in the project shell.

```lean
import Examples.DoubleSubstitution
open SquareKit.DependentPairJudgments.DoubleSubstitution SquareKit.DoubleSubstitutionClient
#print axioms conservative
#print axioms eliminate_graft
#print axioms recover_selected_tree
#print axioms selected
#print axioms no_discharge
```

The generic inhabitation proof uses no axioms given its explicit inputs.
The graft equality uses `Quot.sound`. The concrete recovery and execution
results use `propext`, `Classical.choice` and `Quot.sound`. The negative
control uses `propext`. These are dependencies reported by Lean. We trust
the kernel and the stated encoding of the calculus. Neither a consistency
proof for Lean nor a reduction to a finitistic base follows.

**Next test.** Let an author introduce a binding rule that changes scope.
Require a certificate that accounts for the fresh variable under renaming
and substitution. [#870](https://github.com/VladimirMarko/conaled/issues/870)
is the place to test whether the author can express the required data.
Keep the native choice operation in
[#909](https://github.com/VladimirMarko/conaled/issues/909) separate.
It may require a new semantic operation and needs its own admission argument.
