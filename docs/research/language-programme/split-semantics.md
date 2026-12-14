# Evaluating a compiled split before readback

The [packet observer](../../../Examples/NativeBitPacket.lean) returns
the same policy for two different well-typed programs. Give the gate
a literal true flag in one and false in the other. Both refer to the
open index x. At the very same input one returns x + 1 and the other
zero. This holds even if we supply the same unused bit to both.

The original [execution theorem](branch-model.md) fixes where the bit
comes from. It still applies there. To compare meanings across the
whole translation we can evaluate the target itself. For the
[existing compiler](../../../Examples/NativeBitTranslation.lean) this
gives **equal denotations on all raw expressions at every assignment**.
A separate proof covers the rules of the entire target, including
eliminators the compiler never emits.
The [execution tests](feeds.md) now characterize when feeding the old
input slots is safe after changing the index or flag.

## A local test for a binding compiler

A [template](../../../SquareKit/DependentTheoryTemplates.lean) replaces
a primitive by target syntax with one placeholder per argument.
Interpreting a placeholder requires a function of its bound slots.
For instance, the family of a pair gets one slot. A split branch gets
two. An argument with zero slots supplies a constant.

[Algebra.Implements](../../../SquareKit/DependentTemplateSemantics.lean)
asks whether each replacement gives the original operation for every
assignment of those functions. The source and target share a carrier.
The same test works through a second compiler by composing templates.
The original signatures may bind. In both directions below, an
extension adds finitely many shared nonbinding operations, each of
finite arity. Their interpretations can be arbitrary.

* **Sufficiency.** Evaluate a substituted template by supplying the
  denotations of its argument bodies. Under a binder, weakening the
  argument bodies and extending the assignment cancel. Extra symbols
  can have arbitrary interpretations provided they are shared.
  Induction on programs now gives the result even with free variables.
* **Necessity across these extensions.** Suppose equality holds just
  on closed programs but for every choice of extra operations. For
  each source symbol use its identity template as a program. Add one
  operation per argument, taking all of that argument's bound slots.
  Its interpretation can be any requested function. Translating this
  one program tests the primitive replacement on precisely that tuple
  of functions. This is the converse in `implements_iff`. A fixed
  extension alone need not supply these probes.

The [primitive check](../../../Examples/NativeBitForward.lean) uses
the actual projection templates. After cancelling the vacuous
renamings it is computation. The lifting theorem handles the six
additional symbols at once. Agreement on typehood and membership
then gives equivalence of fitting assignments, truth of each mapped
judgment and semantic validity. This says nothing about whether two
derivations are the same or whether target proofs can be translated back.

## Where typing matters

Use the [original model](../../../Examples/NativeBitValues.lean).
A value is a tree. A pair has two children and no other data.
An assignment can also supply a type predicate. The
[split evaluator](../../../Examples/NativeBitSplit.lean) runs the
branch on the two children. On any non-pair, even a predicate, it
uses two numeric zeroes. This agrees with both projections.
Repacking the defaults never recovers a non-pair.

For a typed pair the first child belongs to A and the second to B
at that first child. Repacking recovers the pair exactly. Hence
the branch result at the rebuilt pair has the required motive at the
original argument. The [rule proofs](../../../Examples/NativeBitSplitRules.lean)
use this fact both to type elimination and to justify eta. They
interpret the two simultaneous slots in order, with the second the
newest telescope entry. Beta evaluates simultaneous substitution.
Congruence needs branch equality only at the two admitted components,
and family equality only on admitted first components.

[Realizes](../../../Examples/NativeBitDeclarations.lean) checks the
shared declarations and their congruences through their operation
map for both presentations. This leaves only the new bit and choice
rows. Each is the image of a valid source row, so semantic agreement
transfers all of them. Structural closure covers arbitrary valid
hypotheses. For this target construction, validity of all closed
derivations is equivalent to the supplied functions being sections.
The choice rows recover both functions pointwise.

[Emitted programs](../../../Examples/NativeBitEmitted.lean) check
the result and its dependent type at every input. Swapping leaves
changes the result. A redundant gate keeps it while changing syntax.
The two literal programs above show why a backend that drops
arguments needs a domain restriction or more information.
[Issue #995](https://github.com/VladimirMarko/conaled/issues/995)
tracks that question.

## Can a projection model always do this?

In the independent [set-family models](../../../Examples/DependentPairTheoryModels.lean)
both projection beta rules are assumed, including transport in the
second fiber. [Reconstruction](../../../Examples/DependentPairReconstruction.lean)
is equivalent to admitting dependent elimination for all small motives.
For necessity ask the motive to witness reconstruction itself.
For sufficiency transport the branch result along reconstruction.
The two projection betas recover the input fields, so this eliminator
computes on constructors and commutes with reindexing. The construction
also works at larger motive universes.

If pairs retain an invisible flag, the constructor sets it to false
and projections forget it. Any inhabited fiber supplies a true-flagged
pair that reconstruction misses. Even elimination without a demanded
computation law fails for all motives taken together. This counterexample
concerns the projection contract. It does not supply a model of the
stronger eliminator rules or assert that every motive is syntactically
expressible in the packet language.

Replay with `lake build Examples.NativeBitEmitted Examples.DependentPairReconstruction`.
