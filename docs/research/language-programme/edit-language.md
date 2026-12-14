# A language defined in one author file

A program temporarily appends 1 to the heading, copies the heading to
the body, restores the heading and appends 0 to the body. On heading
`[0]` and body `[1]` both stack runs print `([0],[0,1,0])` with the
extra stack word `[1]` preserved. This is the
[direct example](document-rows.md) again. This time the
[author](../../../experiments/expressions/documents/author/edit.forms)
defines the language, its two meanings, the translation to expressions,
its preservation argument and the program in the expression reader.

## Run it

From the repository root in the development shell run

```bash
bash experiments/expressions/documents/author/replay.sh
```

The [command](../../../experiments/expressions/documents/author/replay.sh)
builds the library, emits Lean, checks a byte-for-byte replay with
explicit arguments, checks the independent comparison and runs both
stack programs. Keep the printed temporary directory to inspect

* `edit.forms`, the input, and `Authored.lean`, the translation with
  exact source bytes encoded in `sourceHex` and source line comments
* `Authored.log` and `explicit.log`, including the type of each imported
  name, the printed declarations and their axioms. Look for
  `user_built`, `user_simulation`, `user_verified` and `user_checked`
* `Recover.log`, `Equivalent.log`, `BadLower.log` and `ExamplesCheck.log`,
  including the two results in the last file

The reader accepts one file. Edit a copy of the project to try a
different language. For a quick check of just the author's work after
the build, use `python3 scripts/forms.py check file.forms`. An intentional
change in meaning also needs a new comparison contract. The current
replay will reject a change that breaks the chosen example.

## What the author defines

The type `Edit` takes a small carrier and five operations and returns
a value of that carrier. The argument types are written here. There
is no operation-signature grammar to extend. A program can take two
results for sequencing, or one for a temporary heading. Here is the
whole edit after naming its inner sequence.

```text
(def marked () Edit (seq (add red blue) (copy red)))
(def trial () Edit (seq (scope marked) (add blue red)))
```

Red names the heading and the bit 0. Blue names the body and 1. The
file uses bits for both jobs. Swapping those jobs can type check.
The `Generated` predicate quantifies over properties of whole programs
preserved by the five constructors. The author gives a derivation
`built` with the same shape as the program. This repeats work, but
makes an induction principle available without a new reader construct
or a parametricity assumption about all inhabitants of `Edit`.

The two carriers are functions on pages. Each field holds a word in
one carrier and an original field with a suffix in the other. The
author supplies a shared interpreter parameterized by append. Scope
reads the original heading and the resulting body. The predicate
`Good` compares decoding after running on rows with running directly
after decoding, for every starting pair of rows and every document.
The author proves this by five cases, specializes at the identity
rows and proves that projection and extension give the decoded words.
The library supplies compiler correctness. The author composes the
two proofs to show correctness for every generated edit, every input
and every typed stack tail.

## Can a shared mistake survive?

[Recover](../../../experiments/expressions/documents/author/Recover.lean)
instantiates the author program at the independent inductive grammar.
Encoding back gives the original polymorphic program for every
`Generated` witness. Conversely encoding any tree produces a generated
program with exactly that tree. These two equalities recover the
constructors even if the final result loses some writes. Induction on
a tree then compares the folds for any payload and append operation.

[Equivalent](../../../experiments/expressions/documents/author/Equivalent.lean)
uses the marked input **after** proving membership on both sides.
Its output determines the rows, hence we can check the very same
first-order term is produced. [ExamplesCheck](../../../experiments/expressions/documents/author/ExamplesCheck.lean)
separately checks the selected tree and the equation on every input.
For any heading `h` and body `b` the result is `(h,h ++ [1,0])`.
A forged constant passes the marked example. An early restore,
the wrong copy and a suffix observing a leaked heading expose other
errors. Exchange is still impossible and attempted writes are still
unrecoverable from rows. [BadLower](../../../experiments/expressions/documents/author/BadLower.lean)
compiles the first row twice. The two runs agree regardless of their
tails and return the wrong body on the marker.

Run the [copy mutation](../../../experiments/expressions/documents/author/test-copy.sh)
with

```bash
bash experiments/expressions/documents/author/test-copy.sh
```

Both handlers always copy from the heading. The generation witness,
comparison proof, chosen program and stack example all still pass.
Independent readback fails on copy from the body. This test checks
the diagnostic as well as the failing status.

**Unchanged input can acquire a different meaning.** In an isolated
copy of the imports, replace the body of `pushTail` in
`Examples/WordLibrary.lean` with
`(if w.isEmpty then [true] else w,())`. Recompile that module and
`Examples/ExpressionLibrary.lean` before replaying the unchanged
`Authored.lean`. The author proofs still pass, as does the example
with `[true]`. The prepared empty word is now `[true]`. The generic
stack theorem correctly preserves whatever tail arrives. It cannot
check that a helper supplied the intended input. Both `tail_input`
and the all-word equation `repeats` fail. Retain the library revision
along with the generated proof. Byte replay uses the same translator
twice. The independent tree and all-input checks supply separate
semantic evidence for this project. They do not certify the reader on
other files, or recover a unique spelling or proof from a tree.

## Costs and remaining host work

Figures refer to the [original author library](https://github.com/VladimirMarko/conaled/blob/414c2f899b238a3c910224db5aa8e1f6cad5ba9f/Examples/WordLibrary.lean). The later [style experiment](styles.md) adds three exports.

Count physical lines including imports, comments and blanks. There
are 54 definitions and 16 proofs in the author file. The other
figures describe different responsibilities, so adding the columns
would be misleading.

| Part | Lines | Who supplies what |
| --- | ---: | --- |
| Author file | 155 | Operations, both meanings, proofs, lowering, example and tail |
| [New exports](../../../Examples/WordLibrary.lean) | 60 | 30 declarations plus one separate import in the shared expression library |
| [Word target](../../../Applications/Stack/WordCode.lean) | 32 | Six declarations shared with the direct experiment, including suffix emission |
| Direct Lean baseline | 343 | Six modules including composition, characterization of all realizable rows, controls and runs |
| Additional comparison | 219 | Four Lean modules including readback, tree and term identity, controls and actual outputs |

The new exports alone fit under the [72 lines in the earlier
experiment](five.md). Charging the new word target as setup as well
takes us over that figure. Requiring the full independent comparison
costs more than the earlier 60 lines. The tasks differ. The direct
baseline also constructs a source representative for every ordered
pair of rows. Reuse that result through the encoding. The author
file alone does not prove this converse.

The author chooses argument types and induction cases. The host
still supplies dependent typing, a larger universe to quantify over
small carriers, products, bits and lists, equality rules, a fixed
first-order context with one input, and a stack machine. The reader
chooses binder names and emits qualified references. Lean resolves
conversion and implicit arguments, checks proofs and evaluates the
examples. The generation witness is explicit and repetitive. In the
generated file Lean warns about unused binders for operations or
proof cases that a particular definition ignores. The reader has no
anonymous parameter syntax for these definitions.

For callers who only want the final document, selecting two origins
and writing two suffixes avoids both the program and its induction
proof. This allows exchange. It also erases information needed to
count writes. An author who wants to define operations and prove
laws can keep the program and use rows only for execution. The next
[change trial](https://github.com/VladimirMarko/conaled/issues/988)
must measure how much work recurs with the interfaces fixed. This
experiment settles neither independent usability nor core adoption.
