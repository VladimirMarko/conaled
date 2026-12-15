# Which operations does a program need?

An author offers a handler a point and a unary tag. Its recovered
expression calls the body on the tagged seed. A compiler can implement
this expression using only the tag, even when it cannot translate
the point at all.

## Three questions

[FirstOrderSupport](../../../SquareKit/FirstOrderSupport.lean) takes
a small family of typed primitives and a Boolean availability test.
No enumeration or equality test on the family is needed. `Allowed`
keeps exactly the primitives with positive evidence.

| Requirement | Check | Guarantee |
|---|---|---|
| Keep the selected syntax | `literal` | Relabel available occurrences. Translating back gives the identical term, including every let. `literal_iff` proves both directions. |
| Compute the same value in all algebras | `check` followed by [`compact`](compact.md) to keep sharing or `reduce` to reify | `check_iff` and `exists_iff` characterize success. The Boolean check works on two base values without building symbolic output. |
| Keep one chosen meaning | A proof about that interpretation | Failure of the universal test can leave this option open. |

Literal checking handles arbitrary contexts. The semantic test takes
one argument of any first-order type, so it can consume a product
of inputs. The output can likewise contain products or unit.
`Independent` means that any two interpretations on the same small
carrier agreeing on available operations give identical outputs at
every input. `Implements` compares code on the smaller signature
with the original at every full interpretation by restricting that
interpretation. It never assumes each partial provider extends to a
full one. With no full interpretation on a particular carrier there
is no original run there to compare with.

## Why two values decide the universal question

Evaluate on optional syntax. Supply the formal input, projecting its
components as needed. Track absence separately at each base leaf.
An unavailable primitive returns absence at all its output leaves.
An available primitive with a complete argument constructs syntax
using its own symbol. With an incomplete argument it returns absence
throughout. Unit requires no base leaves. Pairing, projection and let
binding use the ordinary interpreter unchanged.

If every output leaf survives, reassemble a typed term. The proof of
`sound` relates each present leaf to what its code computes in an
arbitrary full algebra. An absent leaf imposes no condition. This
works even for a primitive that examines its entire input.
The general [relational comparison](../../../SquareKit/FirstOrderComparison.lean)
transports the invariant through the term.

For the converse erase syntax, retaining only presence. Two full
interpretations on `Option Unit` agree at every available operation,
including on incomplete arguments. In one an unavailable primitive
returns absence throughout. In the other it returns presence throughout.
Start with presence everywhere. The second run stays fully present.
The first is exactly the erased symbolic computation, by preservation
under the erasure map. Thus any missing result leaf gives an actual
distinguishing pair. This pair uses arbitrary algebras. Restricting
their equations, as in [relative recovery](relative/README.md),
can invalidate the test.

## From the author's handler to a stack

The [unary client](../../../experiments/expressions/partial/Unary.lean)
uses the [installed project](capability/README.md). Both checks on the
expression recovered from `taggedHandler` succeed, and the two code
paths agree here. The compiler takes the literal result, reindexes
the sole surviving supplied operation by unit and evaluates the
recipe as an ordinary handler. The intrinsic join and scoped body
remain available. Translating the smaller recipe back gives the exact
original expression.

The target has append and a unary operation that adds a blue letter.
It receives no point, placeholder input or dummy provider. `compiled`
checks equality with the original direct semantics for every author
term, input pair and saved stack. The comparison uses the author's
complete word interpretation. The target itself cannot have a closed
first-order image for the point. Its operations admit an interpretation
on the empty carrier. A point image would evaluate at unit to an
element of that carrier.

The [negative client](../../../experiments/expressions/partial/Reject.lean)
changes the recipe to apply the body to the missing point. An identity
body with two nonempty red singleton inputs then requires the empty
word. Every target term on those inputs returns a nonempty word.
The contradiction holds with any saved tail.

[Further checks](../../../experiments/expressions/partial/Dead.lean)
discard an unavailable component by projection or an unused binder.
If instead a primitive receives that component, the universal test
rejects in this example. For a chosen primitive returning only its first
argument, the same elimination is valid by a separate proof.
`plug_ok` composes implementations by substitution, and `translate_ok`
transports them through an interpretation with an implementation of
each image. A failed input test alone says little about a composite.
The consumer can discard the offending component. Conversely a checked
consumer can expose a missing operation in a new argument.

## Sharing

Use the literal route first if preserving sharing matters. Reification
can expand lets. In the [checked family](../../../Examples/FirstOrderSupport.lean)
a variable is doubled n times, binding each previous result once.
An unavailable point appears in a discarded component. Literal
restriction of the whole term fails. The semantic test succeeds.
Rebuilding produces a tree using 2ⁿ − 1 binary dispatches. A separate
implementation discards the point and retains every let, requiring n
dispatches. Both counts apply on every saved stack shape. Neither
asserts how much physical memory the host uses for syntax. A compiler
can check support without paying the expansion cost, then require
a sharing-preserving implementation where the difference matters.

## Replay

Run `bash experiments/expressions/partial/replay.sh` in the project
shell. The script replays the complete author project, retaining its
source and proof controls, then checks the positive and negative
clients. The source capture and module association have the same
trust boundary as the original project. The proofs of the Boolean
criterion, existence of code and both execution outcomes use only
propositional extensionality and quotient soundness in the axiom audit.
