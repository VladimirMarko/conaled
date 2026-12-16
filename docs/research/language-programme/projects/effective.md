# Which implementation reached the caller?

In #1171, two modules contain the same source call on a word. For
input `10`, one returns `10`, the other `01`. Both have a reflexive
identity theorem. A third runs the bad helper twice and recovers every
word. A fourth returns the expected word and writes an additional line.

Keep the [ordinary compiler and template policies](../runtime/README.md).
Use the experiment below when the claim concerns an effective choice.
A local rewrite explains an intermediate step. The emitted unit tells
us which operations survived. Each alone loses information.

## Replay

Run [the runtime trial](../runtime/README.md#run-a-fresh-build) in the
Linux project shell with matching sources and save its printed directory
as `old`. Then run

```sh
bash experiments/expressions/effective/replay.sh "$old"
```

Keep the newly printed directory as `out`. To check the saved receipts
and regenerate the obligations without recompiling the providers, run

```sh
d=experiments/expressions/effective
python3 -B "$d/trial.py" replay "$out" "$old"
lake env bash -eu -c '
  cd "$1"
  LEAN_PATH="$1:$2/plain:$2/reference:$LEAN_PATH" lean -j1 -EhasSorry Tests.lean
' _ "$out" "$old"
```

Use the absolute paths printed by the scripts. The second command
assumes the original proof modules remain installed. For a fresh
check of those modules use the full replay.

## Checked boundary

[Behavior](../../../../experiments/expressions/effective/Behavior.lean)
gives a direct interpretation and a finite classification of the word
component. The result preserves, reverses or discards the input.
The count of fixed notices is unbounded. Appending the empty word
is a separate leaf. `values` characterizes identity on every word.
`process` characterizes that identity together with zero notices.
The model assumes total calls and one fixed output line per notice.
It does not model arbitrary IO.

[Chain](../../../../experiments/expressions/effective/Chain.lean)
represents an entry by its row number. A row can call an earlier
row, compose two such calls or terminate at one of the specified
leaves. Unknown reachable rows, cycles, forward or dangling references
block admission. Execution is defined separately with a depth bound.
`realizes` proves agreement with expansion on every starting word and
notice count. `agreement` then covers both graphs on arbitrary inputs
when their summaries agree. A successful comparison alone can confirm
that both graphs reverse the word. [Scoped](../../../../experiments/expressions/effective/Scoped.lean)
adds the identity condition and derives the original two-word result
by [the VM criterion](../../../../experiments/expressions/runtime/Contract.lean).
This requires no reproof of the 42 instructions.

A private helper need not itself be a valid public identity operation.
The repeated call in `cancel` has two effective reversals. The result
passes as a public identity. Exposing the single reversal fails. Even
a later constant cannot excuse missing implementation evidence.
Expansion may duplicate an entire subtree at every level. A direct
indexed evaluator of summaries would be preferable for large graphs.

## Recorded choices

[Foundation](../../../../experiments/expressions/effective/pair/Foundation.lean)
defines the common head and the replacement of proxy by reversal.
[Evidence](../../../../experiments/expressions/effective/pair/Evidence.lean)
reads the elaborated body, current compiler simplification and selected
implementation from the environment inside the section containing
the call. Each fixed client has one applicable call. For instance
[Right](../../../../experiments/expressions/effective/pair/Right.lean)
redirects supply to proxy and reaches backwards. The three compiler
diagnostics are collected by the same invocation that emits C.
Initialization of the compiler pipeline already reflects the local
rewrite. The saved base stage shows the replacement. The helper
for append uses `List.instAppend` and `instHAppendOfAppend` before
the later choice of `List.appendTR`. The previous build's direct,
sibling and override probes independently check the selected argument
by inspecting the elaborated application.

| Entry | Local choice | Effective word | Extra lines |
|---|---|---|---:|
| Left | clean | input followed by the empty word | 0 |
| Right | proxy | reversed | 0 |
| Twice | cancel | reversed twice | 0 |
| Noticed | announce | input | 1 |

The [logical proofs](../../../../experiments/expressions/effective/pair/Proofs.lean)
cover all four source calls. Changing just the inline external pattern
to omit the notice produces identical compiler traces for Foundation
and Noticed but changes both C units. This control ends before linking.
The installed comparison executes the original version.

[The certificate generator](../../../../experiments/expressions/effective/certificate.py)
uses explicit templates for the source graphs and checks observations
against them. [The reader](../../../../experiments/expressions/effective/recognize.py)
follows temporaries into the ordered arguments of the selected calls
and returns. Hashes in [the fixture](../../../../experiments/expressions/effective/pinned.json)
restrict the supported source, traces, earlier inspection records
and complete C units. A different rendering can require review even
when the behavior is unchanged. The diagnostic traces are evidence
of these bounded shapes. They do not prove the history of every
optimization. Effective external contracts are explicit, including
the inline notice. The old inline constant is unsupported.

In the [prior example](../runtime/README.md) dormant and local give
identical reports after import. Local drops the saved word through a
reduced-arity wrapper. Dormant passes it unchanged. Nested reaches
reversal through a replacement's own helper. Harmless reaches append
with an empty second argument. The legacy source chains are supplied
from those inspected templates. We do not recover them from C.

[Extensions](../../../../experiments/expressions/effective/extend.py)
compose existing verified shapes without changing the checker.
Two fresh clients end with one and two uses of proxy. The first
reverses, the second restores. For these, the source generator,
the known foundation, the exact sequence of calls in the emitted
body and the saved inventory supply the association. The extensions
are checked before linking and have no process result.

## Cost, trust and alternatives

[The trial](../../../../experiments/expressions/effective/trial.py)
keeps a receipt over sources, traces, object files, oleans, emitted C
and binaries for two builds, plus the two unlinked clients.
[Controls](../../../../experiments/expressions/effective/controls.py)
require rejection for missing or exchanged evidence and altered
statements. Replay assumes the receipt is the original, the reviewed
templates still apply and the old trial is intact. File hashes check
association conditional on these roots and collision resistance.
They do not establish a trustworthy build. The original proof clients
and generated obligations must also be checked. No checker here
proves the extractor, the C semantics, compiler and linker, ownership
operations, runtime, external implementations or initialization.
Process observations include exact stdout, empty stderr and success
for the sampled invocations, given the fixed driver and environment.
Other effects or inputs are outside those tests.

One development run of Lean 4.35.0 took 2.77 seconds to compile the
seven modules with scope reporting and 3.02 with diagnostic tracing
also enabled. All seven C files matched across builds. Object
generation and linking took 3.29 and 3.70 seconds. The 32 invocations
took 0.80 seconds. Checking both inventories and reading the pinned
inputs took 168 ms. Checking the pins and generating the obligations,
including the extension bodies, took 0.78 ms for this case. There were
105,176 bytes of pinned inputs, a subset of the data processed.
Those intervals exclude the independent older trial, negative controls,
separate extension and quiet builds, and proof elaboration. Timing
varies with host load. There is no speed claim.

The [design assessment](effective-review.md) favored keeping both
forms of evidence and stating the public boundary explicitly.
