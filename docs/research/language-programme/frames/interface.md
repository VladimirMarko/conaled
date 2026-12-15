# Complete frames for the installed author project

Independent interface assessment for #1054 at
`2d963012b771dd40358b104ebe652c2f21a06165`. Short file names below refer
to `experiments/expressions/capability/`. References such as
`Bridge.transport` name the file and declaration.

## Recommendation

Keep `Frames.framed` as the binary program. Give backend authors three
local representation goals and derive the scoped comparison from the
existing author law. The strongest evidence is `Frames.lean:23–62`.
The same code can take two variable words, construct two reads and a
reset by append, and run under arbitrary binders. Its carrier and
decoder currently use tokens containing entire words. The compiler
itself operates on `BinaryCode` independently of that choice.

Keep the ordinary interfaces. The author's `verified` reserves the first
input for empty (`author.forms:122–181`). `Context.supplied` widens the
environment by one fixed slot. `Client.cleared` provides an actual
nullary target operation. Both of the latter return literal words for
all input pairs. Framing changes the input and result observations.
`Point.criterion` still precludes the corresponding uniform literal reset
without a fixed empty coordinate. `Context.encoding` assumes global
operation preservation and two nonempty decoded inputs.

## What an implementation owes

Freeze two executable functions `L,R : Word → Word` and one executable
`D : Word → Option Word` before choosing any term or inputs. Run
`binaryRun Word appendWord s (framed t) (L x) (R y) z`. For all installed
terms, inputs, tail shapes and `z : StackOf s`, applying `Prod.map D id`
to the result should give `(some (user_direct t x y), z)`. Even a saved
word that would fail parsing must come back untouched. This follows
from `Examples/ScopeLibrary.lean`, `executes`, once the result relation
is proved. It also compares directly with `Prod.map some id` applied to
the run in `Client.cleared`. The original `Frames.executes` preserves a stack of
streams, a different type.

Use one relation `C u w` saying that raw output `u` represents `w`.
Require successful decoding on related pairs and closure under paired
append. The three local goals, for every input pair, are

* `C (L x ++ L x) x`
* `C (R y ++ R y) y`
* `C (L x ++ R y) []`

No raw input needs to be complete. These goals are specific to the
chosen templates. Other implementations can supply other reads and
point code. A uniform relation also permits appending complete results
from different requests. For these templates, a common adapter at
`x = y ≠ []` makes the first and third raw results identical. A single
successful decoder would have to return both `x` and `[]`. This test
alone leaves other templates open. Testing the three decodes alone would admit a
decoder that rejects a second frame and fails on `cat xref yref`.

For arbitrary trailing bits, take `D [] = some []` and define `C u w` by

```
∀ r, D (u ++ r) = Option.map (w ++ ·) (D r)
```

Success follows at the empty suffix. Closure follows by reassociating
append and applying the two hypotheses in sequence, including failure.
This version preserves malformed suffixes as failures. Closure on
complete words alone does not imply that stronger condition. For example,
accept every even-length word as empty, additionally accept the single
bit 0 as empty, and reject the other odd lengths. The even-length words
form a closed representation of empty, yet appending 0 to a nonempty
even-length word breaks the suffix equation. This separates the laws
only. The example represents just one semantic value.

## Derive the scoped law once

`Bridge.transport` compares folds through a function preserving the
operations everywhere. Using the raw decoder as that function would
lose the essential restriction. There is a direct paper derivation for
any `Handler n` satisfying `Arity.Law`.

1. For related algebras on small carriers `A,B`, use the carrier of
   pairs with a proof of relatedness (`SquareKit/Relations.lean`,
   `Relational.witness`). Pair both initial arguments. Lift the binary
   operation componentwise using closure. Lift each declared operation
   by projecting its argument family to either carrier and applying
   the supplied compatibility law. At arity zero this requires a pair
   of related points.
2. Both projections preserve these operations. For `Bridge.Respects`,
   use function extensionality on the pointwise equal argument families.
   Apply `Bridge.transport` to each projection of the same installed fold.
   The resulting pair's proof relates the two original folds. Rewrite
   the implementation fold using `Arity.exact_install` to match
   `Lower.lower`. The existing `transfer` proof in `Bridge.lean:15–30`
   handles fresh assignments. No new handler proof field is needed.
3. For fixed inputs let `A = BinaryCode`, `B = Word`. Relate code to
   `w` when evaluating it at the adapted inputs yields a raw word
   related by `C` to `w`. Binary call evaluates to append. The local
   goals supply the two arguments and the nullary operation. Use
   `Evidence.constant` and the actual `user_active`, `user_blankOps`
   and `user_direct`. Only the proof uses relation witnesses. The executable
   code and decoder never receive a semantic witness.

For a smaller reset-only change, parameterize the existing
`Frames.simulation` proof by the representation and three goals. It
already uses `transfer` and applies the related body at the point.
The projection proof earns its extra setup if another handler can use
it. Test `Evidence.unary` with the same authored `user_taggedHandler`,
supplying reset for the nullary operation and doubling by append for
the unary operation. The installed `user_capture` should yield
`y ++ y ++ x ++ x` under that changed provider. Distinct singleton
words reveal reversal. Preserve `Client.order` separately for the
original provider that appends blue.

## Construction and evidence limits

A candidate binary token starts with a position bit, emits 0 then
the payload bit for each letter, and ends with 1. A parser reading at a
token boundary recovers the tag, payload and untouched remainder by
induction on the payload. Read tokens in pairs, emitting the first
payload for equal tags and empty for unequal tags. Reject truncation
and unpaired tokens. This gives the three suffix equations directly,
even for empty and identical payloads. The procedure reads no source,
term identifier or input side channel. Each token costs `2n + 2` bits
before duplication. Both tokens must be traversed even for reset.

I checked a private Python model on all pairs of words of length at most
three and every suffix of length at most eight. The two reads, reset,
first read followed by reset and second read, and doubled second followed
by doubled first passed 574,875 suffix comparisons. Single tokens failed
decoding. These were raw word tests. The projection argument, parser
proof and proposed installed specializations have not been Lean checked
here. I inspected the pinned sources and replay procedure without
running a shared build. No prior work on this comparison or peer drafts
informed the assessment.

Retain the source and proof-reference controls in `Check.lean`,
`Evidence.lean` and `replay.sh`. They compare selected imports and
applications under the captured environment. They do not certify an
independent translation from bytes through the whole dependency closure.
The codec and generic bridge would be host work. An author trial would
still be needed to measure the effort of supplying another interpretation.
