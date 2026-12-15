# What does a binary frame cost?

## Recommendation

Keep the complete-frame argument. Test a binary serialization of its tokens
with the existing `framed` code. It preserves the two input slots, ordinary
append and the original typed word stack. It requires a different input
convention and output observer. Prefer a real point or a supplied empty slot
when available to clients needing literal output. Even an optimal binary
encoding under the contract below sometimes has a long raw result for the
program that always returns empty.

All source locations refer to `2d963012b771dd40358b104ebe652c2f21a06165`.
The capability files are in `experiments/expressions/capability/`.

## Contract and construction

Fix independent functions of the two input words, one program per source
term for all assignments, and a fixed partial decoder of the result alone.
Observe success with the exact direct word and equality of the entire saved
stack. Also record the cost of preparing both inputs, raw length, append
calls and copied list cells, decoding inspections and output length. These
are structural costs. Time, allocation by a particular runtime, instruction
counts and lowering costs need separate evidence.

The strongest reason to retain `Frames.lean:15–61` is that the three complete
frames already suffice for the author's scoped action. Its proof works
under arbitrary fresh assignments and any following stream. No decoder
has to reconstruct the source or find the binding depth. The current
`Stream` stores a whole word per element and changes the type of the saved
stack. The [capability report](https://github.com/VladimirMarko/conaled/blob/2d963012b771dd40358b104ebe652c2f21a06165/docs/research/language-programme/capability/README.md#encoding-the-inputs)
makes this distinction explicit.

Here is a paper construction. Encode a token by a tag bit, then `0b` for
each payload bit `b`, then a single `1`. Write `L` for tag 0 on the first
input and `R` for tag 1 on the second. Empty payloads give `01` and `11`.
Every bit string in a payload is admissible. At a payload boundary the next
bit uniquely selects either termination or one more bit. In particular
there is no search for a delimiter inside unescaped data.

Consume tokens in pairs. Skip the first payload and emit the **second**
payload exactly when the tags agree. Reject a truncated token or unmatched
final token. Thus `LL`, `RR`, `LR` contribute the first word, second word
and empty respectively, even on equal inputs. The pinned decoder emits
the first payload instead. The two agree on generated pairs, and can
disagree on other pairs with equal tags. Choosing the second lets a
one-pass reader decide before the first payload bit to be emitted. It needs
only finite control plus the output sink. Rejecting malformed input without
ever releasing a partial result requires a transactional sink, buffering or
a validation pass. A decoder that constructs a list by repeated end-append
can also incur quadratic work. Use direct construction or a reversed
accumulator with a charged final reversal.

Each complete frame `f` contributing `w` leaves the parser in its initial
state. For every raw suffix `s`, including malformed ones,

```
D (f ++ s) = Option.map (w ++ ·) (D s).
```

This equation composes by associativity. With `D [] = some []` it yields
successful decoding. It fails for arbitrary token fragments. For example
`D L` fails and `D (L ++ L)` succeeds. The proposed proof replaces the
three leaf obligations and the append lemma of `Frames.simulation`, retaining
`exact_install` and `transfer`. The reset discards the seed and installs the
point for the body (`Client.constant_recipe`, `author.forms:110–131`).
This gives the induction step even under repeated nesting. Apply
`Examples/ScopeLibrary.lean:25–33` at `Word` and decode only the first
projection. No parser condition applies to saved words or products.

## Where the work goes

Use immutable singly linked lists and charge each append one call and
one copied spine cell per element of its left operand, sharing the right
operand. Count every use in the emitted expression tree. Assume no
common-subexpression memoization or alias-sensitive optimizations.
`Examples/QueueLibrary.lean:8–9` and `Examples/WordLibrary.lean:24` give
the carrier and operation. This model does not assign a byte size to a
Lean list cell.

Let input lengths be `m,n` and token lengths `A = 2m+2, B = 2n+2`.
After interpreting reset, count surviving first, second and empty leaves
as `p,q,r`, with `k = p+q+r` and decoded length `W = pm+qn`.
Count only joins and leaves that reach the emitted tree. In particular
discarded seed subterms may still cost work during compilation.

| Route | Preparation | Raw result | Append calls | Observation |
|---|---|---|---|---|
| Target point, `Client.cleared` and `Lower.emit` | Original pair | `W` bits | `k−1` plus `r` separate point calls | Literal |
| Distinguished slot, `Context.supplied` | Extend environment by one empty list | `W` bits | `k−1` | Literal, with projections from the wider context |
| Pinned `Frames` | Two singleton lists with tagged references to existing payloads | `2k` outer cells | `2k−1` | Inspect pairs and copy `W` payload cells under this model |
| Serialized pairs | Read `m+n` bits and construct `A+B` bits once | `F = 2pA + 2qB + r(A+B)` bits | `2k−1` | Inspect `F` bits and produce `W` bits |

The token implementation can share payload references when copying the
outer list. Sending those values by value includes `2pm + 2qn + r(m+n)`
payload bits in addition to tags and boundaries. Reusing prepared binary
inputs can save adapter work on later calls. Each logical occurrence still
contributes its full encoded length and decoder scan. With no point or
extra slot, unrestricted literal execution fails already for `Context.need`
by `Point.criterion`. Keep `Context.restricted` and `Context.specialized`
as literal controls. The former fixes the first input to empty, and the
latter realizes just the sample by projecting the second input.

For the exact copy charge sum the raw lengths of left children at **every**
append node, including joins inside a frame. For `r` repetitions of `LR`
alone, the frame joins copy `rA` cells. Combining them copies an additional
`(A+B)r(r−1)/2` for a left fold and `(A+B)(r−1)` for a right fold.
With 16 resets and two 1024-bit words this gives **524,800** versus
**94,300** copies for the same 65,600-bit result decoding to empty.
The point and slot versions copy zero payload cells for this tree. These
are useful controls for any reported linear cost. Reassociation changes the
copy charge. Erasing neutral leaves before emission can reduce this whole
example to one frame if proved for the chosen observation.

## Limits and a smaller alternative

There is an unavoidable worst case even after such erasure. Each adapter
must be injective by correctness of the corresponding source projection
with the other input fixed. Among all length-`d` inputs to either adapter
at least one has encoded length at least `d`, since only `2^d−1` shorter
words exist. Choose both witnesses independently. Every binary program
then returns at least `d` raw bits. To derive this with `Point.binary_rel`
use the relation “the first word has length at least `d`”, ignoring its
second argument. Append preserves it. This covers arbitrary binary code
including lets. Apply it to `need`. The bound concerns raw length, with
no corresponding lower bound on newly allocated cells or the work of
every possible observer. A projection can return a shared pointer.

A cheaper asymmetric code is `L`, `RR`, `RL` for first, second and empty.
After an initial left tag emit its payload immediately. After an initial
right tag skip that payload and require another token, emitting its
payload only for a right tag. These frames also return to the initial
state. They save `pA` raw bits and `p` appends but require changing
`framed` and its decoder together. Swapping the preferred side favors
other workloads. The symmetric version is the smallest change to the
pinned compiler. Neither construction establishes optimality.

## Validation and remaining test

I inspected the pinned source and report independently. I had inherited
thread coordination history and the shared brief, with no prior work on
this design and no access to peer conclusions during the assessment.
A private Python model checked both codes for all pairs of words of length
at most three. Per code it checked 85,725 leaf and arbitrary suffix cases
(suffix length at most six), and 27,225 sequences of up to four frames
including the empty sequence. It also reproduced both copy totals above.
These finite checks exercise serialization and decoding. They do not run
the installed language or verify a Lean implementation.

For acceptance, prove the arbitrary-suffix law and execution theorem on
the installed language. Include a nested body reading an outer reset, an
inner reset and both free variables in a discriminating order, with an
unmatched tag in a saved word. Check a truncated suffix fails while the
same bits saved on the stack are returned unchanged. Replay the two
association orders with independent counters and unchanged decoded output.
This separates correctness, streaming behavior and copy charges.
