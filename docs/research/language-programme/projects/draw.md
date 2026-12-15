# What is shared by a draw used twice?

On the tape `01`, bind one draw to a variable and print the variable
twice. The answer is `00`, with `1` still unread. Sequencing two
draws gives `01` and empties the tape. On `00` the printed words
agree. Observing the remaining tape still separates the programs.

## Run either client

From the project root in the development shell, build a standalone
Lean client and run it with two open word arguments and a tape.
A dash means the empty word. The driver starts with a saved word
`11` underneath the program's inputs.

```sh
d=experiments/expressions/draw
base=$(mktemp -d)/base
bash "$d/manual.sh" "$base"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"
  lean -j1 -EhasSorry --run "$1/Manual.lean" shared - 1 01' _ "$base"
```

The author client imports the same support. Keep `base` and `d` from
above. To try another input replace the last three arguments.

```sh
lake build Examples.ExpressionLibrary Examples.ProjectEntry
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"
  python3 scripts/forms-project.py run "$2/Draw.forms" twice - 1 01' _ "$base" "$d"
```

| Entry | Meaning | Word on `- 1 01` | Unread |
|---|---|---|---|
| `shared` | Bind a draw and concatenate two reads of the variable | `00` | `1` |
| `twice` | Concatenate two successive draws | `01` | `-` |
| `skip` | Bind a draw and return the first open word | `-` | `1` |
| `nested` | Bind twice, then return the outer value, inner value and second open word | `011` | `-` |

Run `bash experiments/expressions/draw/replay.sh` for both clients,
their joint proof and the finite comparison. The printed directory
keeps the source translations, separate module checks, selected entry
outputs, the rejection of an altered translation and the table of
observations. The tests use a fixed saved word. The compilation
theorem quantifies over every well-typed saved stack.

## Scope and state

A phrase takes a finite tape and either fails or returns a word
and the unread suffix. Concatenation runs its right child on the
suffix left by the first. Binding does that too, makes the first
word available in the second child, and discards it from the final
output. Binding evaluates its argument once even if the body ignores
the new slot. A variable leaves the tape untouched. The draw in
`skip` consumes one bit or fails on an empty tape. Failure of either
child discards both words and the remainder. This contract
does not require physical early termination.

[The author](../../../../experiments/expressions/draw/TapeExample.forms)
supplies the signature, the number of variables in scope at each
argument, both interpretations, local proofs and four programs.
[A second file](../../../../experiments/expressions/draw/Draw.forms)
imports these choices, specializes the execution proof to the saved
word and selects four entries. The [ordinary client](../../../../experiments/expressions/draw/Ordinary.lean)
uses a three-constructor datatype. The author file uses an optional
bit with a dependent eliminator. Neither route needs a new compiler
primitive for running a source phrase.

The [design comparison](draw/synthesis.md) identified a difficulty
already in concatenation. Its second child acquires no source
variables. It still needs a larger target context because a let
stores the first result. [The open fold](../../../../experiments/expressions/draw/World.lean)
separates those two changes. A child accepts a target context change
and expressions for its new source variables. An assignment for
the old variables moves along that change. Its proof needs exactly
the corresponding stability of the value relation.

[The translator](../../../../experiments/expressions/draw/Tape.lean)
uses a pair of optional words for a completed phrase. A target let
binds the pair once. Its projections supply the bound variable and
the next tape. One primitive reads a bit and a second checks two
packets, concatenating or discarding the first word. The latter
does not establish which tape was used. The proof of `build_ok`
depends on the second translation receiving the right projection.
[The local law](../../../../experiments/expressions/draw/Steps.lean)
specializes this result to both sequencing and binding. The
[compiler proof](../../../../experiments/expressions/draw/Interface.lean)
uses the open fold and the ordinary stack compiler theorem.

## What the observations establish

[The comparison](../../../../experiments/expressions/draw/Relate.lean)
maps ordinary syntax to the installed signature, proves agreement
on arbitrary terms, checks the four selected trees and compares
the four installed executors on every request. A separate check
compares each entry's five named references with its selection
file. This leaves the [usual trust boundary](entries.md#trust-and-replay)
for libraries, parsing, choice of reference files and actual execution.

[The controls](../../../../experiments/expressions/draw/Control.lean)
count draw instructions in compiled listings. Duplicating the same
read of the original input uses two instructions and still returns
`00` on `01`, leaving `1`. Applying `Term.sharePair` preserves
this value and uses one instruction. Passing the unread suffix to
the next draw changes the answer. Neither a count of instructions
nor the final word alone identifies the intended state transitions.

The controls check all zero- and one-bit tapes and the four two-bit
inputs. In output order `00, 01, 10, 11`, the counts are `2, 0, 0, 2`
for a shared draw and `1, 1, 1, 1` for two draws. Dividing the count
of `01` by four [recovers](../../../../experiments/expressions/draw/Mass.lean)
the existing shared and independent singleton masses. This is a
deterministic enumeration with a uniform choice of input tape.

## Preparation costs

The two baseline clients were written by the same coordinator.
The counts below include imports, comments and whitespace. Use
`wc -lc` on the indicated groups. Existing imported modules and
generated files are outside these counts.

| Baseline files | Lines | UTF-8 bytes |
|---|---:|---:|
| World, Tape, Steps, Interface and Endpoint in Lean | 276 | 9,712 |
| Ordinary and Manual in Lean | 67 | 2,437 |
| TapeExample.forms | 99 | 5,174 |
| Draw.forms | 43 | 2,227 |
| Four selection files | 24 | 640 |
| Relate, Observe, Control and Mass in Lean | 191 | 7,443 |

The common library contains the new target representation, open
fold and proof, sequencing and binding rules, compiler application
and command boundary. The author syntax makes the eliminator and
its motives explicit and names imported declarations one at a time.
The Lean route uses pattern matching and implicit arguments. Its
manual dispatcher has no separate five-name selection files or
individually packaged proof for each choice. Both use the same
open compilation theorem. The comparisons and controls in the last
row are additional verification work. The [elaboration case](../../dependent-elaboration-cases.md#checking-projected-entry-points-1108)
arose in this last group.

## Extending both languages

The [protocol](../../../../experiments/expressions/draw/challenge/protocol.md)
and clients were fixed with the tools at
[56403bbb](https://github.com/VladimirMarko/conaled/commit/56403bbbdd1ae95f480c8f0abd7007fd2bb07c02).
The uncommitted baselines are preserved here. An independent
[setter](../../../../experiments/expressions/draw/challenge/setter/setter.md)
chose the request and supplied the reference and controls. I clarified
before release that a precise argument with a recorded formalization
gap would suffice for the old syntax. Both authors proved the
stronger result. Only the [request](../../../../experiments/expressions/draw/challenge/setter/request.md)
was released from the setter's materials. The authors worked in
separate fresh contexts with their respective baseline, compiled
support, repository documentation and local tools. Isolation was
by instruction on a shared host. The setter and both authors used
the requested configuration gpt-6.3-astra with high effort. Exact
deployment revision is unknown. The trial imposed no time or token
cutoff. The [checksums](../../../../experiments/expressions/draw/frozen.sha256)
cover the frozen files and submissions. The original reports refer
to temporary workspaces. Use the replay below in a fresh checkout.

The new operation imprint takes a body with one bound variable
and a source that supplies its value. The source runs first. Its
word appears before the body's output. This combines the retained
output of concatenation with the scope of binding, with the two
children presented in the opposite order to their execution.

The [Lean author](../../../../experiments/expressions/draw/challenge/ordinary/ordinary.md)
added one constructor alongside a wrapper for all old symbols.
The [project author](../../../../experiments/expressions/draw/challenge/forms/forms.md)
wrapped the old tag in another optional type. Both reused the
sequencing theorem, applied the old laws unchanged and checked
the result for every open program with every saved stack. Neither
needed another host service. Their implementations independently
embed all old terms and prove preservation under binders.

| New client files | Lines | UTF-8 bytes |
|---|---:|---:|
| Postcard.lean | 105 | 3,536 |
| PostcardChecks.lean and PostcardMain.lean | 43 | 1,838 |
| Imprint.forms | 59 | 2,769 |
| Legacy.forms | 103 | 5,272 |
| Postcard.forms | 63 | 2,854 |

These counts omit the selection files, shell driver and reports.
The authors reported about three and six minutes respectively,
including verification and reporting. Each saw just one change.
Neither file sizes nor times estimate a general productivity ratio.

The striking cost on the project path was proving that the old
programs still work. Applying the operation map constructor directly
introduced an implicit lambda. A wrapper at the two concrete
signatures left metavariables unsolved. A wrapper abstracting both
signatures and using their actual projections succeeded. The Lean
author also had a failed rewrite under an extended environment.
The project author expressed the induction in the language using
the imported recursor. The mathematical library already supplied
enough power. A useful next library operation would include old
syntax and transport its interpretation and compiler proofs when
a signature gains an operation. Try explicit adapters first. Keep
the author responsible for the semantics and law of the new case.

## What the independent checks add

The [reference](../../../../experiments/expressions/draw/challenge/setter/Reference.lean)
reads three bits a, b, c, forms the label by appending b to the
first open word and emits the label twice followed by c, a and the
second open word. Any shorter tape gives failure. Accidentally
reading the label instead of the older bound bit a passes the
visible example because both happen to be the singleton zero.
On inputs `10 01 01001` the intended output is `1011010001`
and the captured one is `101101010101`. Both leave `01`.

After collecting the submissions I proved
[ordinary agreement](../../../../experiments/expressions/draw/challenge/FromDirect.lean)
for the complete installed reply on every request. Then I
[mapped](../../../../experiments/expressions/draw/challenge/Agreement.lean)
the extended ordinary syntax to the project syntax, reusing
`meaning_map`. The two binder counts agree at each child but did
not convert on a variable index. Giving both children separately
and splitting the naturality proof by index resolved this. The
comparison proves equality of execution on every translated
term and identifies the chosen syntax tree. It checks the second
installed reply against the same reference. The final comparison
again needed the entry projections reduced separately.

The frozen trial includes its own proof of `meaning_map`. For new
clients use [`UnaryBody.meaning_map`](../../../../Examples/UnaryReadings.lean),
which arrived after the freeze. It requires each operation to preserve
meaning for every assignment and choice of target children.

Run both replays from the repository root, preserving the temporary
directory printed by the first command.

```sh
d=experiments/expressions/draw
log=$(mktemp)
bash "$d/replay.sh" | tee "$log"
bash "$d/challenge/replay.sh" "$(sed -n '1s/^Evidence in //p' "$log")"
```

The second replay checks the frozen files, both selections, an
altered translation and four runs per route. It compares the
project command with the hidden observation too. Direct execution
can use the ordinary build above, build `Examples.ProjectEntry`,
copy the three Lean files from `challenge/ordinary` into the build
directory and run the commands in the ordinary report there.
All proof guarantees retain the baseline's runtime assumptions.
