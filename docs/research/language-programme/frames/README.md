# Can an append-only stack reset a word to empty?

**Yes, if the caller can change the input representation and decode
the result.** Keep the two binary inputs, ordinary append and the word
stack. For results that must compose, use a different role bit at the
two input positions. For one final answer, the same input encoding
works at both positions. The cost of decoding may be substantial.

## What a client observes

The [author project](../../../../experiments/expressions/capability/author.forms)
has two free inputs x and y. Its reset handler runs the body with a
fresh empty word. It supports nested binders, reads of outer variables
and concatenation. The [literal controls](../capability/README.md)
remain independent. A caller can supply a point or keep a distinguished
empty slot and obtain literal outputs. Without either, the two
nonempty inputs already rule out a literal reset by append alone.

In this trial two independent functions prepare x and y. The compiler
chooses one program per term. Run it with those two prepared words,
then decode the result once. The decoder takes only that word.
It receives no program, input pair or evidence. We require success
with exactly the author's answer, and preservation of the entire
typed saved stack without decoding any part of it.

There are two additional questions. Can a consumer append completed
results before decoding, even across different assignments? Can it
append arbitrary unfinished bits and observe a failure? The complete
frame contract below specifies both. The final answer contract leaves
both open.

## Complete frames

For decoder D, let raw word u represent answer w when, for every
suffix s,

    D(u ++ s) = Option.map (w ++ ·) (D s)

Require D of the empty word to succeed with empty. This makes complete
representations decode correctly by themselves. They compose by
associativity. An invalid suffix remains invalid behind a complete
frame. Raw fragments can fail by themselves yet succeed in pairs.

The [codec](../../../../experiments/expressions/frames/Codec.lean)
starts a token with a position bit, then writes 0 and the bit for
each input bit, then 1. Each word has a unique payload boundary
from the starting position. Scan two tokens. Skip the first payload,
remember its role and emit the second payload only if the roles match.
A truncated token or unmatched final token fails. This choice agrees
with the [old stream observer](../../../../experiments/expressions/capability/Frames.lean)
on generated pairs. On other well-formed pairs with equal tags but
distinct payloads it deliberately returns the second payload. The role
comparison precedes any emission. The Lean function constructs a list
after checking its suffix recursively. A streaming implementation that
can roll back partial output on failure remains separate work.

Write L and R for the two prepared inputs. The
[scoped comparison](../../../../experiments/expressions/frames/Framing.lean)
reuses the original `Frames.framed` program. Its theorem `sufficient`
takes just three complete representation proofs.

| Raw frame | Answer |
|---|---|
| LL | x |
| RR | y |
| LR | empty |

`observed` supplies them from the codec. `executes` then proves the
stack contract for every author term, both inputs and every tail.
The [nested example](../../../../experiments/expressions/frames/Cases.lean)
combines both reset values with y followed by x. An unmatched bit
breaks decoding when appended to the raw output and is preserved
unchanged when saved on the stack.

### Why no new preservation field is necessary

For any supplied handler satisfying its existing law, pair two related
carriers using [relation witnesses](../../../../SquareKit/Relations.lean).
Closure gives operations on pairs, including related values for each
nullary operation. Both projections preserve the operations. Apply the
[existing transport theorem](../../../../experiments/expressions/capability/Bridge.lean)
to each projection of one installed fold. The proof component of the
result gives the relation between the two folds. This derives `related`
without changing the handler.

The proof applies to the code and word pair, even though the raw decoder
does not preserve append globally. It also applies when the authored
tagged handler is given a different provider that doubles its argument.
On the installed capture term the result is yyxx. The original blue
letter provider still has its separate [order theorem](../../../../experiments/expressions/capability/Client.lean).

## Limits

The [collision proof](../../../../experiments/expressions/frames/Limits.lean)
needs only that repeating a complete result always decodes to the
corresponding repetition. No decoding assumption on arbitrary suffixes
is needed. When the same nonempty payload x at both positions gives
the same input word u, every binary program returns a positive power
of u. The proof uses the binary relation on arbitrary terms including
products, projections and lets. If the read program returns m copies
and the reset program returns n copies, repeat the read result n times
and the reset result m times. The bits are identical. One answer is
nonempty and the other empty. Thus the two prepared words must differ
at each equal nonempty input. No distinction on the empty pair follows.

The [final-only implementation](../../../../experiments/expressions/frames/Final.lean)
drops the role bit. During compilation use optional binary code, with
absence representing the empty contribution. Concatenation skips absent
contributions. Emit one header copy of the first input, followed by any
surviving code. The same payload encoding serves both inputs. The fixed
decoder skips the first payload and concatenates the rest. The result
and saved stack are correct for all terms. But concatenating two
independent reads of the same one-letter first input gives three
letters. The second header is now data.

Even a final-only observer faces a size constraint. Each adapter is
injective by correctness of its source reference. For any k, some
k-bit word has an encoding at least k bits long. Start at k zeros.
Whenever the encoding is shorter, pad it to k bits with zeros and a
single marker before the encoding. The padded function is injective
and misses the all-zero start. Its orbit cannot stay forever among
k-bit words. The proof removes a visited word from an explicit finite
list at each step. This is a constructive counting argument, with no
claim of efficient search. Select the two witnesses independently.
Every binary program then returns at least k raw bits, even if the
decoded answer is empty. This says nothing about allocating fresh
cells or a particular decoder's running time.

## Costs

The [price calculation](../../../../experiments/expressions/frames/Price.lean)
uses the same projection argument to relate generated code to a fold
on sizes. `charges` proves the raw length and primitive count, and
`calls` transfers the count to compiled code on every stack shape.
The third component counts copied cells under a specified model.
Each append copies its left spine and shares its right operand.
We evaluate this model on the emitted expression, without charging
host compilation, list headers, instruction dispatch or storage reuse.

For inputs of lengths m and n, prepare A = 2m + 2 and B = 2n + 2 bits.
Read each input once. Reusing prepared inputs can save this step.
For p first reads, q second reads and r empty leaves in the surviving
tree, put k = p + q + r. The following accounting follows by summing
the leaves and one append per internal node.

| Route | Raw length | Append calls | Other work |
|---|---:|---:|---|
| Supplied target point | pm + qn | k − 1 | r point calls |
| Extra slot | pm + qn | k − 1 | Store and access an empty word |
| Original token stream | 2k outer cells | 2k − 1 | Retain payload references and decode pairs |
| Binary pairs | 2pA + 2qB + r(A+B) | 2k − 1 | Scan every raw bit on success and emit pm + qn bits |

The final-only route prepares 2m + 1 and 2n + 1 bits. It emits a
header of 2m + 1 bits and one payload per surviving nonempty-code
contribution, using p + q append calls. The decoder scans all those
bits on success. Even an empty input word has a payload terminator.

With 16 resets on two 1024-bit inputs, the binary pair route gives
65,600 raw bits and 31 calls for an empty decoded answer. Left
association costs 524,800 modeled copies versus 94,300 on the right.
The point and slot routes copy zero payload cells here. These are
structural counts. They do not measure physical memory or wall time.

## Assessment

The [brief](brief.md) asked for independent assessments before the
construction. They describe the earlier project at `2d963012`.

* The [interface assessment](interface.md) suggested reusing the
  binary program with three local goals. Both installed handlers now
  exercise this approach. Use it when a consumer can keep results
  encoded across concatenations.
* The [limits assessment](limits.md) separated final answers from
  composable results. A common adapter suffices for final answers.
  The checked obstruction for composition needs only repetition.
  The stronger tests for commuting inputs and the proposal to let
  both encodings agree on empty are still arguments on paper.
* The [cost assessment](cost.md) motivates emitting from the second
  payload and counting copies separately. Its asymmetric alternative
  uses L, RR and RL. It can shorten frequent first reads but needs a
  different compiler and decoder. The symmetric choice lets us test
  exactly the old program on the ordinary stack. No optimality follows.

Prefer the literal route when a target point or fixed slot is available.
Even one reset can leave a large encoded result. If only the final word
matters, dropping absent contributions before emission avoids charging
a pair per reset. These findings concern host implementations of an
existing author project. They leave author effort for new codecs open.

## Replay

Run `bash experiments/expressions/frames/replay.sh` in the project
environment. It reruns the [capability experiment](../capability/README.md)
and checks the six modules against that generated project, including
the [examples](../../../../experiments/expressions/frames/Cases.lean).
The output names both evidence directories. The proof starts at the
installed Lean objects. Checks of selected proof references do not
establish a translation theorem from arbitrary source bytes.
