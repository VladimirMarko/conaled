# Calculating operand order

For [#1336](https://github.com/VladimirMarko/conaled/issues/1336), let the
author write an ordered concatenation and let the library supply a local
projection equation for each available operation. This suffices to calculate
two target programs. The same calculation also compiles the wrong answer
faithfully. A separate assertion is what distinguishes the intended answer.

## One expression, two vocabularies

[Source](../../../../experiments/expressions/words/Source.lean) asks for
`c ++ (a ++ b)`. The summary of a word in a window records the word if it
occurs as a contiguous factor, and one overflow value otherwise.
[The provider laws](../../../../experiments/expressions/roles/Summary.lean)
say that carry on two summaries projects concatenation in argument order
and roll projects concatenation in reverse order.

[Order](../../../../experiments/expressions/words/Order.lean) makes each
provider choose an orientation and prove its equation on projected words.
The compiler author supplied the two possible wirings. The library author
selects and justifies one per provider. There is no search over arbitrary
adapters. Every summary has a word representative, including overflow.
Consequently `Provider.adapt` gives the required product on **all** cells.
The reversal cancels the library reversal locally. The other nodes need no
knowledge of the provider.

| Target primitive | Derived tree for the request |
| --- | --- |
| carry | `(carry c (carry a b))` |
| roll | `(roll (roll b a) c)` |

Each target vocabulary has one indexed binary gate. The reversal is a
choice of child wiring before the ordinary Cartesian compiler runs. See
[FirstOrderCompiler.compile](../../../../FirstOrder.lean) and the
[stack calculation](../../../../Applications/Stack/Machine.lean).
The code operates on summaries. In one route, concatenate words and project
the result. In the other, project the three inputs and run the generated
stack code. `projected` proves agreement for every expression, window,
input triple and typed saved stack. `executed` covers arbitrary input cells
without choosing representatives at run time. Both keep the actual tail.
Printed instructions specialize to an empty tail and the empty window.
The tree display describes wiring, not chronological instruction order.

## Compiling a submission without assuming intent

The [reader](../../../../experiments/expressions/words/explain.py) uses the
ordinary forms parser on the binary fragment of the saved clients. It
reports the definition line and the paths of the calls in the original
syntax, resolves local carry and roll aliases and writes a word tree in
concatenation order. Its two translation rules are handwritten. Run the
result beside the ordinary emitted module. Lean checks the source bytes
against the embedded hex string and the tree interpretation against
`user_link` by definitional equality. The latter check relies on the
transparent operations of this fragment. Neither a matching file alone
nor a printed explanation certifies a translation. The generated
`faithful` theorem connects arbitrary-tail execution to the installed
definition. These checks rely on the ordinary emitter for the association
between source and installed module. They do not verify the Python parser,
the displays or a general source language.

Only [Check](../../../../experiments/expressions/words/Check.lean) imports
the [independent assertion](../../../../experiments/expressions/roles/Intent.lean).
`Expr.square` and the installation equality supply its window-independent
premise for any accepted tree. The resulting equivalence compares word
functions on **all** inputs. The existing [trial](../roles.md) supplies
the separate positive and negative checks.

| Submission | Order | Satisfies assertion |
| --- | --- | --- |
| types | abc | no |
| laws | cab | yes |
| wrong control | bca | no |
| laws after rebinding upper to carry | abc | no |

For a = 01, b = 1 and c = 0, abc gives 0110 and cab gives 0011.
Window 0101 loses both words. Window 0011 distinguishes them.
Rebinding upper in the successful file invalidates both the byte check
and the old interpretation even though the first sample still agrees.
Regeneration with the new binding recovers faithful code and the negative
check. Keep checking available without the explanation tool.

## Repair with equal access to the laws

After the first three cases, freeze Order, Source, Check and the reader.
The implementer then chose a second expression using a twice and b three
times, discarding c. Two fresh isolated agents each got one submission,
the same alias definitions and equations, and the following task. No
project search, edits, execution or feedback were allowed. Only one saw
the original paths, order and both calculated trees printed by the tool.

> Repair `(upper s (lower s b a) (lower s (upper s a b) b))` to
> yield b ++ a ++ b ++ a ++ b for every input. Change exactly one alias
> occurrence, no other edits. Give the repaired expression and the original
> order as five letters.

Both reported babba and changed the root to lower. The original reduces
the proposed equality to commutation of two arbitrary words, false for
0 and 1. [Transfer](../../../../experiments/expressions/words/Transfer.lean)
proves the repaired word equation by associativity and reuses the stack
theorem for every provider. The ordinary checker accepts both files.

On this change the handwritten target makes four operation choices and
requires one alias edit. The direct Lean specification uses four appends.
The same four internal nodes determine both generated targets, with zero
new provider laws, target edits or local correctness proofs. The independent
transfer assertion and proof still cost work. Setup includes a grammar,
two source decoding rules, two provider entries with one existing law
each, general compiler proofs and installation checks. This counts final
source obligations, not runtime savings. The cases were small, the author
knew the library and the two trial agents had the same facts. Neither
needed a second attempt. Actual model settings, timing and token counts
are unavailable. There is no demonstrated repair advantage here.

Use the calculation for explicit word expressions. Retain the cheaper
ordinary check and optional explanation for existing programs. The
structural assumptions in the lowering remain a question for #1367.

## Replay

From the repository root in the development shell run
`bash experiments/expressions/words/replay.sh`. This reruns the original
authoring checks, emits the additional clients and prints both listings.
The stale definition errors and the failed commutation proof are expected
negative controls. The repair responses are fixed inputs to this replay.
