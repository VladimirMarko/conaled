# Closing the source acceptance proof

[Issue #1024](https://github.com/VladimirMarko/conaled/issues/1024)
asks who checks the result passed from a runtime validator to a client.
For the first [scoped project](scopes.md), the kernel now checks the
complete reading, declaration comparison and choice. In the [receipt](../../../experiments/expressions/materialize/Receipt.lean),
`success` has no premises. It says that `check base live current.toUTF8`
succeeds with the single-pass variant and 53 authored declarations.
`closed` combines this with the named execution proof. The
[consumer](../../../experiments/expressions/materialize/Use.lean)
obtains the concrete answer `((x ++ y) ++ x) ++ (x ++ y)` and the
original stack tail for all x, y and all typed tails.

**Keep direct replay available on demand.** An ordinary author still
compiles without this validator. Use the staged reading for diagnosis.
The included text, the captured records and the loaded modules need
a trustworthy association with the intended files. A change behind an
unchanged wrapper shows exactly where that requirement matters.

## Replay

From the repository development shell run the following commands on
trusted inputs. The first prints an evidence directory. Supply that
path as the last argument of the second.

```sh
bash experiments/expressions/materialize/replay.sh
bash experiments/expressions/materialize/controls.sh /path/to/evidence
```

The ordinary [scoped replay](../../../experiments/expressions/scope/replay.sh)
and [runtime validator](correspondence.md) still work independently.
The materialized route starts with the same reader and installed client.
It writes a proposed `.once` tag, then checks that choice. It does not
use a successful run of the older driver as a proof.

## Design challenge and decision

All three independent assessments used the [brief](../../../experiments/expressions/materialize/brief.md)
and the published #1021 implementation. Their initial reports and
measurements are preserved separately from the combined experiment.

* [Contract](../../../experiments/expressions/materialize/contract.md)
  identified the exact finite set of lookups and showed that an unchanged
  wrapper can conceal a change to its argument. Keep the finite observation
  and test the dependency separately.
* [Engineering](../../../experiments/expressions/materialize/engineering.md)
  isolated a failure to reduce the original string search and checked a
  replacement scanner on all 110 entries. Use the scanner on the source
  and on the recognition patterns.
* [Alternatives](../../../experiments/expressions/materialize/alternatives.md)
  showed that splitting `nilIndex` into two names with no gap preserves
  the characters. Demand exact tokenization as well as the bytes. Compare
  a second path that checks both token and group proposals.

### A changed reader

The former reader inserts spaces by string replacement and splits on
spaces. Kernel decision stuck even on tiny replacement and split
expressions. Direct decision on the whole file also exceeded recursion
depth at defaults and at 1,024. I changed the shared [reader](../../../experiments/expressions/correspondence/Reader.lean)
to accumulate a reversed word, flush at either parenthesis, space, tab,
CR, LF or EOF, and retain both parentheses as tokens. The identifier
test, grouping stack, term budget, entry grammar, reference checks and
selection rule remain. This is a different implementation of tokenization.
No general extensional equality with Lean's former string operations is
claimed.

The [direct reading](../../../experiments/expressions/materialize/Evidence.lean)
uses [literal_text](../../../Examples/CharacterSource.lean) from the
[full-text trial](input-cost.md) to compare the separately included
file with the proposed text, then the text with a list of characters.
Its proof term is reflexivity. A general UTF-8 equation and
`String.toList_ofList` let the kernel check the scanner and parser on
the proposed characters against the exact list of declarations.

The [staged reading](../../../experiments/expressions/materialize/Stages.lean)
uses the former tokenizer as an independent token producer and checks
its output by the new scanner. It also compares both recognition
patterns at runtime. The producer proposes a stack grouping and the
kernel checks it before checking the entries. This redoes deterministic
work at each stage. The separate proofs expose the first disagreement.
The grouping equality exceeded elaborator depth at defaults and 1,024
with ordinary `rfl`. As in the literal tactic, an explicit kernel
conversion check followed by an ordinary reflexivity term passed at
default limits. `staged_success` and `success` prove the same equation.
The staged module imports the receipt to share its lemmas. Its proof
of the reading uses the three intermediate equations.

### What was captured

The 6,486-byte [input](../../../experiments/expressions/scope/words.forms)
has 57 imports and 53 declarations. [Capture](../../../experiments/expressions/materialize/Capture.lean)
reads the bytes, checks the UTF-8 round trip at runtime and builds
ordinary data declarations by quotation. The reference module loads
`Examples.ExpressionLibrary` before the project directory enters the
search path. It records all 57 imports. The live module imports the
actual generated project and records those 57 imports and all 53
authored definitions and theorems. Each table is a list of keys and
complete supported Lean constant records. The reference and live
queries are proposed by the producer. Kernel success requires lookups
for the independently checked reading. Duplicate source names or
missing required entries cannot pass.

[Validation](../../../experiments/expressions/materialize/Validation.lean)
checks the entire ordered list in its changing prefix context. It uses
the existing [structural checker](../../../experiments/expressions/correspondence/Source.lean).
The imports compare supported definition records and imported theorem
interfaces. Explicit authored proofs compare the ordered core expression
including the positions of their references. Binder labels are erased
in this projection. The special instruction to compute a proof fixes
its statement and requires a proof body. It makes no reference choice.
[Finite visibility](../../../experiments/expressions/materialize/Visible.lean)
proves that agreeing on the queried records suffices for equal validator
results. The proof says nothing about names outside the query.

The [selection proof](../../../experiments/expressions/materialize/Selection.lean)
checks the two literal pieces of the first pattern separately. It
assembles the character lists by a general append lemma and verifies
the result against the entries. Eager unfolding of the concrete string
concatenation in a combined probe took over 10 GiB of resident memory
before I stopped it. Sharing the general implication and providing
the choice explicitly avoided large conversions. Compiling the two
lookups as executable definitions also triggered an IR check failure
and a compiler panic in a private probe. They are proof-only data, so
the retained definitions use `noncomputable`. The completed proofs use
default limits and ordinary kernel checking throughout.

## Controls and limits

The [controls](../../../experiments/expressions/materialize/controls.sh)
compile the modified projects before comparing them. For each crossed
translation the kernel verifies the first difference.

| Change | Observation |
|---|---|
| Replace the older slot and adjust the expected answer | The first disagreement is `finish`. |
| Replace the proof of `reads` by a chain at the same proposition | Fresh replay accepts it. Comparing the changed object with the original reading rejects at `reads`. |
| Insert `id` into the imported definition of zero | The first disagreement is `nilIndex`. |
| Prepend space, tab, CR and LF | The old literal comparison fails. Fresh replay succeeds with the same count and choice. |
| Replace the proposed tag by the two-pass choice | The receipt proves that equation false. The earlier client replay also tries the wrong choice against the lowering. |
| Keep `pushTail` fixed and change its helper from identity to the empty list | Replay succeeds. The kernel verifies equal wrapper observations and different helper observations. The same display request supplies 11 in one case and the empty word in the other. |

The last test builds two local library variants. The program still
preserves every **supplied** tail. To claim the same displayed result,
also justify construction of that input. To claim dependency integrity,
pin a suitable closure or verify an adequate observation separately.
A direct import comparison cannot do that job.

The receipt is indexed by the UTF-8 encoding of the included string and
the finite records. File choice, IO, binary capture, environment selection,
quotation, module installation and stable object association remain host
boundaries. The theorem checks the interpretation of those data. Neither
a successful compilation of some other module nor copying an earlier
receipt binds it to a new environment. The second consumer checks its
requested text again and assumes the same installed artifacts. Generated
machine code, process execution and subsequent changes on disk are
separate observations. This result adds one example of evidence for
[#481](https://github.com/VladimirMarko/conaled/issues/481). It supplies
no production build reuse contract or general Lean backend.

## Cost of the evidence

One local run on Lean 4.35.0 with warm dependencies and one worker per
Lean process gave the following costs. Wall time includes import,
generation within commands, elaboration and writing objects. Type checking
is the cumulative Lean profiler category in each module. Sizes are for
that module's main object, excluding its imports.

| Module | Wall seconds | Type checking | Object bytes |
|---|---:|---:|---:|
| Reference capture | 1.21 | 2.6 ms | 177,464 |
| Live capture and quotation | 1.20 | 5.9 ms | 551,512 |
| Direct reading | 2.43 | 1.26 s | 23,560 |
| Declaration validation | 5.12 | 3.90 s | 8,456 |
| Pattern selection | 4.01 | 2.81 s | 95,352 |
| Receipt | 1.22 | 4.9 ms | 78,944 |
| Additional staged route | 3.67 | 1.44 s | 385,952 |
| Second consumer in a separate invocation | 1.11 | 0.52 ms | 33,112 |

The generated project was 36,989 bytes. The reference and live rows
include the cost of querying and quoting, with no separate measurement
of those two operations. The two reading rows cover different work.
The staged row includes the alternative producer, extra checks and
separate intermediate objects. It shares the literal proofs and
declaration validation. There is no observed speed advantage for
retaining all intermediate syntax on a single request. Reusing an
already checked receipt greatly reduces further type checking, subject
to the capture conditions above. The cost of proving freshness of an
entire dependency closure remains open.
