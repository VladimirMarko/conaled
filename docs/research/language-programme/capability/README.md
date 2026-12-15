# What must a target provide?

A source author wants a binder that runs its body with the newest
variable set to the empty word. Existing stack code can concatenate
two words. Can the compiler find an implementation?

**The answer depends on what has to be preserved.** For a program
that returns the newest variable, unrestricted literal append fails.
For a body that concatenates that variable with the second input,
a projection suffices. For the whole scoped language, framing two
tagged inputs works if the interface admits an output decoder.
[Issue #1043](https://github.com/VladimirMarko/conaled/issues/1043)
keeps all three observations separate.

## Try the author project

The [ordinary source](../../../../experiments/expressions/capability/author.forms)
defines operations by a type of symbols and a number of slots for each.
A provider consumes a symbol and a family of arguments. A nullary
operation has no positions. It can choose any value. Neither left nor
right identity is built into that choice.

The author defines the preservation requirement `Natural`, packages
handlers with proofs, and proves closure under invocation and body
application once. The checked handlers use the same `makeAction`.
Both leave concatenation unchanged.

| Author choice | Recovered expression | Checked use |
|---|---|---|
| One nullary symbol | Apply the body to the point | Setting the point to empty clears the fresh variable. |
| A nullary and a unary symbol | Apply the body to the unary operation on the seed | The unary operation appends blue. A nested term returns the tagged second input followed by the tagged first input. |

The second handler never invokes its nullary operation. The full
provider still supplies it. [Exact recipe checks and stack runs](../../../../experiments/expressions/capability/Client.lean)
cover both handlers. `cleared` and `tagged` quantify over every raw
scoped term, both input words and every saved typed stack. The nested
order control distinguishes two values of the same type. Even adding
an empty word to the old target [cannot produce this output](../../../../experiments/expressions/capability/Blue.lean)
on a red input and an empty one. Append and empty preserve absence of blue.

## Recovering first-order implementations

[Representation](../../../../SquareKit/FirstOrderRepresentation.lean)
works with the existing one-base-type terms, including unit, products,
lets and arbitrary typed primitives. A request assigns a function from
the input type to the output type for **every** small carrier and
interpretation of the primitives. The theorem `representable` gives
a necessary and sufficient condition for one term to realize it.
Every function between carriers preserving the primitives must also
preserve the requested operation.

For sufficiency, use terms of base type in the input context as a
carrier. Project structured results to their leaves. Reassemble
products before making a primitive call. Evaluation of these terms
preserves the operations, so applying the law to evaluation recovers
the requested behavior on an arbitrary input. For necessity, apply
the existing relational evaluation theorem to the graph of the given
function. The witness is executable if the request is executable.
This construction takes a family as input. It does no proof search.

The theorem `admission` applies the construction to each source
primitive at once. A provider sends each target algebra to a source
algebra on its carrier. It arises by pulling back along one syntactic
interpretation exactly when each target homomorphism also preserves
the supplied operations. [Stack execution](../../../../Applications/Stack/Representation.lean)
uses those images. [Legacy programs](../../../../experiments/expressions/capability/Legacy.lean)
can therefore run unchanged at source against either extended target.
The preserved observations are the output and tail. Instruction identity,
cost and uniqueness of the term are separate questions. In the
[product example](../../../../Examples/FirstOrderRepresentation.lean),
reconstructing the projections gives different syntax with identical
semantics, and may duplicate a primitive.

The [arity adapter](../../../../experiments/expressions/capability/Arity.lean)
stores an argument family as a product ending in unit. The handler
takes the seed as input. The recipe algebra has a binary operation,
an operation for the local body and a call for each supplied symbol.
The theorem `law_iff` shows that the handler obeys the author's law
exactly when evaluating its recovered term gives the same handler.
This equality ranges over all interpretations. One installation can
require less, as in the [earlier comparison](../law/README.md).

The [scoped comparison](../../../../experiments/expressions/capability/Bridge.lean)
uses the author's action and the library's transfer theorem under
arbitrary fresh assignments. [Lowering](../../../../experiments/expressions/capability/Lower.lean)
interprets the body operation during compilation. Only the binary
operation and the declared symbols remain as possible primitives.
No change to the compiler, stack instruction grammar or forms reader
is needed for a new finite arity. A target still owes an implementation
of each requested symbol and evidence for the comparison being made.

## How much capability is missing?

| Contract | Outcome and evidence |
|---|---|
| A closed image for the point | [Impossible](../../../../experiments/expressions/capability/Legacy.lean). A binary algebra on the empty carrier could evaluate that image on unit. Even a provider without the preservation law would give syntax by specialization. |
| A single binary program returning empty on a set of word pairs | [At least one fixed projection must suffice](../../../../experiments/expressions/capability/Point.lean). Evaluate the program on two Boolean markers with left projection. The resulting marker selects an input that must be empty whenever the append result is empty. Knowing that some input is empty per run fails on the two opposite assignments. |
| A distinguished generator or restricted assignments | [`supplied` and `restricted`](../../../../experiments/expressions/capability/Context.lean) use an extra fixed slot or reserve the first input. The latter proof uses the author's own `verified` for arbitrary second input and tail. The caller supplies the point in both cases. |
| A new binary meaning | [`alternative`](../../../../experiments/expressions/capability/Context.lean) uses a binary test that returns empty on the diagonal. It supports the whole reset language under that interpretation. Neither unit law holds. |
| A particular client | [`specialized`](../../../../experiments/expressions/capability/Context.lean) compiles the sample to the second projection using left identity. [`erase_iff` and `flip_client`](../../../../experiments/expressions/capability/Point.lean) test a different handler. For the identity body, dropping the point application there requires precisely right identity for every seed. A binary operation that ignores its second input can also hide an unimplementable point. |

A handler's naturality is conditional on the providers corresponding.
For reset, testing the identity body already forces the point relation.
Requiring unit equations from every algebra instead would exclude the
raw syntax used in recovery. A representation theorem restricted to
lawful algebras needs another argument.
See [recovery under equations](../relative/README.md) for that argument and
[missing operations](../partial.md) for dropping an unused point.

## Encoding the inputs

[The obstruction](../../../../experiments/expressions/capability/Context.lean)
survives a change of carrier if decoding takes every binary application
to append and the two starting values decode to nonempty words.

[Frames](../../../../experiments/expressions/capability/Frames.lean)
use a weaker condition. Supply two singleton streams tagged left and
right. Joining left to left encodes the first word. Right with right
encodes the second. Left with right encodes empty. Decoding consumes
tokens in pairs. A complete encoding of a word must contribute that
word before the decoded result of **any** suffix. This invariant
composes under append, including inside the scoped body.

The resulting binary program works for every reset term. Execution
preserves the actual stack of streams, decoding only the result.
The caller must prepare the tags, change the representation of the
stack and decode the output. Individual input tokens fail the full
homomorphism test. This accounts for why the impossibility theorem
does not apply. No efficiency advantage is claimed.

[Binary frames](../frames/README.md) put the payload back on the ordinary
word stack and compare the two observation contracts.

## Author effort and evidence

In this 13,523-byte file the first 57 lines take 4,177 bytes, including
imports, the preservation interface and reusable handler combinators.
Adding the second profile, provider, handler, action, direct semantics
and order check takes 1,438 bytes from line 182. The author still writes
explicit indices and types. The generic action and the proofs for
operation invocation and body application are reused.

The ordinary emitter and the first-input implementation work independently
of recovery. The host supplies the general arity conversion, the recovered
term and the stack bridge. It names each specialization and proves its
connection to the installed direct meaning. The symbol choices, handlers
and proofs are ordinary definitions. No operation-specific parser or
core typing rule was added.

[Check](../../../../experiments/expressions/capability/Check.lean) uses
the existing independent forms reader to resolve every source entry and
compare it structurally with the imported environment. [Evidence](../../../../experiments/expressions/capability/Evidence.lean)
checks the actual applications of the selected handler proofs in the host.
Replacing an explicit proof by another proof of the same type fails these
comparisons. The checks concern selected references. Trust still includes
the environment capture and imports. This trial does not certify the full
dependency closure or reconstruct a second scoped tree from bytes.
The execution theorem applies to every term of the installed language.

The [brief](brief.md) and initial [author](author.md),
[compiler](compiler.md) and [semantics](semantics.md) assessments
compare earlier prototypes. The delivered construction uses arbitrary
finite arities, a single authored action builder and a unary operation
on the actual seed to distinguish the binders. The assignment criterion
now extracts a fixed input by evaluation.

## Replay

From the repository root in the development environment run

```sh
bash experiments/expressions/capability/replay.sh
```

The [script](../../../../experiments/expressions/capability/replay.sh)
reports a fresh evidence directory. It replays ordinary emission, checks
155 entries and compiles both clients. Expect two intentional failures
in the output, one at `localLaw` and one at `Capability.constant`.
The script checks their diagnostics. Generated code includes unused
binder warnings. The positive modules are standalone experiments.
The reusable representation theorems, stack bridge and product example
are in the integrated build.
