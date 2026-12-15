# What runs when the author calls a program?

A supplier that reverses its input passes the original saved-word
example. Give it `10` instead of `11` and the scoped program still
returns `01001`, but its saved word comes back as `01`. A replacement
inside a helper has the same effect even when the chosen supplier
has a logical proof of identity.

[Issue #1056](https://github.com/VladimirMarko/conaled/issues/1056)
compares an ordinary build with explicit implementation choices.
The [design assessment](synthesis.md) explains the observation and
the alternatives. See [the ordinary client](../scopes.md) to keep
using the original interpreter.

## Run a fresh build

In the Linux project shell from the repository root, run

```sh
bash experiments/expressions/runtime/replay.sh
```

Set `out` to the evidence directory it prints. Invoke a particular
installation directly with three bit words. Use a dash for empty.

```sh
"$out/plain/bin/scoped" 0 1 10
"$out/harmless/bin/scoped" 0 1 10
```

Both print `01001 10`. The trial checks exact output bytes including
the final newline, empty standard error and exit status zero. Five
malformed requests per build must produce no standard output, the
diagnostic `expected three bit words, - for empty` with a newline on
standard error, and exit status one.

## What Lean checks

The [author file](../../../../experiments/expressions/scope/words.forms)
binds t = xy and u = tx, then emits ut, where juxtaposition means
concatenation. The existing independent [tree](../../../../experiments/expressions/scope/Direct.lean)
and [comparison](../../../../experiments/expressions/scope/Compare.lean)
pin the binding and the selected example. Replaying the ordinary
runner with x = 0 and y = 1 checks the original `11` case.

A [small machine](../../../../experiments/expressions/runtime/WordVM.lean)
uses tagged data and can reject a bad stack. Its only primitive is
word append. [Erasure](../../../../experiments/expressions/runtime/Bridge.lean)
maps each typed instruction to one untyped instruction. The
simulation covers every program over the singleton binary signature,
with a well-typed initial register and stack. It proves successful
execution with exactly the encoded final state. The only primitive
case uses membership in the singleton signature to determine the
argument and result types.

[The export](../../../../experiments/expressions/runtime/ExportCode.lean)
applies the existing categorical compiler to the translated author
term. [The equality](../../../../experiments/expressions/runtime/Exact.lean)
checks that the [42 instructions](../../../../experiments/expressions/runtime/Program.lean)
linked into the small runner are exactly that erasure. The initial
list came from evaluating the export. The proof checks the list by
reflexivity. Changing the first duplication to a unit instruction
fails the check. The executable needs neither the translator nor
the proof imports at runtime.

[The contract](../../../../experiments/expressions/runtime/Contract.lean)
relates the same calculation to the translated program with a
supplier parameter and to the separate scoped tree with identity
supply. It projects the saved word out of the singleton typed tail.
For each x, y and w the result has exactly the expected word and
saved w if and only if the supplier returns w. The parser and word
renderer agree with those in the existing project library by
definition. The proof does not cover command-line IO, code generation,
linkage, loading or resource limits. It also does not give costs for
the original interpreter.

## Which implementations qualify?

The comparison concerns only the [supplier module](../../../../experiments/expressions/runtime/Supplier.lean).
The [driver](../../../../experiments/expressions/runtime/test.py)
uses the reviewed plain template and constructs [eight builds](../../../../experiments/expressions/runtime/variants.py)
in separate directories. Each one compiles the proof bridge again.
The restricted policy requires the plain source. The second policy
also accepts exactly the template with `implemented_by harmless`
on `supply`. It uses `append_empty` and `replacement` from the
contract. Appending the empty list preserves the saved word for
every input. Both policies require the expected imported attributes
for all seven named functions of the template. Unknown changes are
outside the accepted set even when a particular invocation succeeds.

| Build | Restricted | With replacement | Saved on 11 | Saved on 10 |
| --- | --- | --- | --- | --- |
| plain | yes | yes | 11 | 10 |
| harmless | no | yes | 11 | 10 |
| empty | no | no | empty | empty |
| backwards | no | no | 11 | 01 |
| nested | no | no | 11 | 01 |
| dormant | no | no | 11 | 10 |
| local | no | no | empty | empty |
| external | no | no | empty | empty |

We execute rejected builds deliberately as controls. Each still
proves the logical identity result. In nested, even the first
replacement has a valid identity proof. Its helper runs reversal.
The emitted C for the caller invokes reversal directly. Looking
only for the helper symbol would miss the change.

[The inspector](../../../../experiments/expressions/runtime/Inspect.lean)
reads the implementation target, active compiler simplification
and C external entry after ordinary import. Dormant and local have
identical reports. Both contain an additional logical identity
with an empty implementation. A local compiler simplification
sends the original call to that identity only in local. The rule
has gone out of scope by inspection time. In external, the inspector
finds inline C that always returns zero. The interpreter reports
a missing native implementation for `keep`. The binary executes
the inline code. The [toolchain assessment](toolchain.md) traces
these mechanisms in the pinned compiler.

These checks rely on a reviewed build recipe and trusted libraries.
For instance the inspector sees a rewrite to `List.appendTR` and
a named external for string append. It samples the wider execution
path. It cannot certify all transitive selections in arbitrary
modules. Require new evidence for a different template or toolchain.
For a caller retained across a library change, see the
[separate mixed-generation trial](../projects/closure.md).

## Which instance does the provider use?

The [driver](../../../../experiments/expressions/runtime/test.py)
also checks three small, clean builds. Each Provider defines
`selected x := act x`. Caller imports Provider and Other, which
introduces a higher-priority instance. Each Choice module checks the
actual instance argument in the body of `selected` and proves the
result at "x" by reflexivity against an independent literal.
`Choice.out` records the argument and implementation attribute.
The last two columns check process output, including the newline.

| Directory | Provider imports | Instance | Replacement | Logical | Lean | Native |
| --- | --- | --- | --- | --- | --- | --- |
| sibling | Tone | soft | none | soft | soft | soft |
| direct | Other | loud | none | loud | loud | loud |
| override | Tone | soft | overrideAct | soft | loud | loud |

For a client requiring soft, only the sibling control meets both
the logical and execution checks. A later sibling import leaves
the elaborated call intact. A direct import changes the call itself.
The replacement preserves the logical result while defeating the
process expectation. These controls each add four Lean modules
compiled to C, four object compilations, one link, one logical
inspection module, one Lean run and one invocation of the linked
file. They are independent of the eight scoped installations and
their admission policies. For each control inspect `commands.jsonl`,
`Choice.out`, `lean.out` and `native.out`.

## Evidence and work

The [replay](../../../../experiments/expressions/runtime/replay.sh)
checks the input and Lean template digests, builds the translation,
direct tree and comparison once and runs the ordinary client. A
negative control builds a different instruction module and checks
that the equality proof fails. Per variant the trial compiles four
Lean modules for native execution and four more for the proof.
One further Lean invocation records 13 to 15 named inspections.
The policy comparison uses seven of those rows. The same builds
serve both policies. No additional compilation is needed to compare
their decisions.

Each native build uses four C compilations, one link and one copy
to a dedicated bin directory. On the trial machine the plain build
produced 110,309 bytes of C, 148,168 bytes of objects and a 4,177,800
byte executable. The harmless build produced 109,956 bytes of C,
147,560 bytes of objects and the same executable size. None of these
sizes imply implementation equality. The driver runs two interpreter
queries and twelve binary invocations per variant. The [fixtures](../../../../experiments/expressions/runtime/cases.py)
include swapped inputs and empty words. They also check selected
fragments of the C caller as regression evidence for this compiler
version. This text check does not recover general dataflow.

Inspect `commands.jsonl`, the numbered output and error files,
`Inspect.out`, `call.txt`, `libraries.out` and `hashes.json` inside
each build directory. The driver checks the digest after copying and
before each invocation, which adds twelve more full binary reads.
The hashes identify the selected files within the experiment. They
do not authenticate the producer or prevent mutation during execution.
Trust the reviewed inputs, coherent fixed imports, compiler and linker,
runtime libraries, operating system and stable filesystem. The ordinary
interpreter route remains separately usable. General artifact reuse
and a universal process guarantee remain open.
