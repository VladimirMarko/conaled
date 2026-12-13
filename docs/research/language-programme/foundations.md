# Which principles does the first compiler need?

**Keep #356 as the first execution test.** Require a second author to add
a primitive, give it two interpretations and prove a comparison that preserves
the selected result. Record which laws the author supplied, which the checker
derived and which remain assumptions. This would test the
[language direction](../../language-direction.md#the-author-should-be-able-to-factor-out-the-setting)
before deciding what belongs in a kernel.

The [client](../../../Examples/DependentPairSharedClient.lean) makes a sharp
distinction. At index 6, both 0 and 6 inhabit the required fiber. Any
observation identifying them loses the ability to reject the wrong answer
from that observation alone. The representation can vary provided the
requested observation recovers the selection. `compiled_image` also relates
the native derivation, exact quotation and execution for every bounded
source proof and environment. It leaves arbitrary target proofs open.
[Code.substitute_run](../../../Examples/DependentPairSharedSubstitution.lean)
already gives the ordered environment calculation by two applications.
Requiring another law for this example would duplicate evidence.

## Two different foundational experiments

[Hilbert’s 1927 lecture](https://www.marxists.org/reference/subject/philosophy/works/ge/hilbert.htm)
asks for a consistency argument using concrete reasoning about formal proofs
when admitting ideal propositions. Borrow the question about extensions.
For a first, deliberately narrow conservativity test, add a derived rule
abbreviating two successive typed substitutions, as in
[twiceTyped](../../../Examples/DependentPairSharedTyping.lean). Fix the old
conclusions to be native typing judgments. Transform **every**
extended derivation of such a judgment into an old derivation of that same
judgment by recursively expanding the rule. Check that expansion commutes
with any open assumptions the rule permits. Prove preservation of the
selected packet separately. Conservativity alone only promises some old
proof. Success here would cover a derived rule and leave genuine new axioms
untested. It would give no finitist justification of Lean.

[Simpson, §4](https://sgslogic.net/t20/papers/hilbert-jsl-1988.pdf#page=9)
describes reverse mathematics by proving a theorem equivalent to a principle
over a weaker base, for example reversing to weak König’s lemma over RCA₀.
Try an analogous reversal for a compiler law. This is a mathematical
experiment about target assumptions, outside the classification of subsystems
of second-order arithmetic.

In [FirstOrder](../../../FirstOrder.lean), fix the target, denotation and
primitive meanings. Assume every `Sound` equation except `primitive`.
Adding that equation suffices for universal compiler correctness by
`compile_sound`. Conversely, apply universal correctness to
`prim p (var here)` in context `[a]` at `((), x)` for any primitive
`p : Prim a b` and input `x`. Compilation gives composition of the
primitive with the second projection. The composition and projection laws
recover the missing equation at every input.

The base matters. Take natural numbers as the base. Give target arrows a
function and a Boolean tag. Use ordinary function operations and mark only
primitive arrows. Have composition compose the stored functions and
clear the tag. Let denotation return zero for marked natural outputs and
otherwise use the stored function. A successor primitive stores successor
yet fails its law. Every compiled term still works since primitive use
always passes through composition. This paper counterexample drops the
composition law. Check both directions and the counterexample before using
dependency lists to recommend requirements.

## Trust and limits

Replay evidence without search. Compare named input against independent
scope fixtures because a checker can validate a misread program. Document
remaining trust in parsing, Lean checking, build inputs and actual execution.
The [audit](../../adr/0010-composition-and-proof-audit.md) restricts transitive
axioms of checked declarations. It cannot identify the weakest object logic.

I inspected sources at `3ed4e983` and read the shared brief and
[prior proposal](../language-resources.md). I saw no other challenge reports.
I ran no Lean checks or author trials. The reversal, counterexample and
extension test await formalization.
