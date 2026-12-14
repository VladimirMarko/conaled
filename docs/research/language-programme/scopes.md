# Compile two nested scopes

The author writes one [source file](../../../experiments/expressions/scope/words.forms).
It defines the signature, scope rules, constructors, two ways to interpret
a program, their compatibility proof and a program called `example`.
In familiar notation it reads

```text
let t = x ++ y in
  let u = t ++ x in
    u ++ t
```

Here `x` and `y` are arbitrary words of bits. With 0 and 1 the first
binding yields 01 and the second yields 010. The answer is 01001.
Changing the last reference from t to u gives 010010. The two programs
agree on empty inputs. Both are legal, and each agrees with its own
compilation. Only one implements the requested formula.

## Run the program

In the project development shell at the repository root, with the
pinned dependencies installed, run

```sh
bash experiments/expressions/scope/run.sh example 0 1
```

The driver builds the imports, checks the exact translation, builds
the independent comparison and lists the executed program. Expect
`result 01001` and `saved 11`. Use `-` for an empty word. The compiled
program takes a pair of words at execution time. Changing the words
requires no new source. The driver deliberately starts fresh each time.
To reuse the very same generated modules, put its printed directory
in `out` and run

```sh
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean -EhasSorry -j1 --run Run.lean example - 1
' _ "$out"
```

This gives 11, with the saved word unchanged. Reuse assumes that
the files, built objects and their imports remain intact. To inspect
the evidence, compare `words.forms` to `Project.lean` in that directory.
Look for the source line comments, `user_example` and `user_checked`.
The generated declarations have types, bodies and axiom reports in
`Project.log`. Inspect `explicit.log` for inserted arguments. The proof
of `user_translated` uses `transfer` with `user_joinLaw` and
`user_localLaw`. The proof of `user_verified` combines it with
`executes`. The client applies `user_verified` to the selected tree.
The [driver](../../../experiments/expressions/scope/Run.lean) states the
result for the very bytecode it executes and **every** saved word.

## What the author controls

The alphabet of operations has two symbols. Both have two children.
Only the body of a local binding sees an extra slot. The author defines
this table with `count` and `depth`. Variables are either new or inherited.
The expression reader checks declaration names and forbids shadowing.
The names t and u in this file stand for explicitly chosen slots.
The object-language binder is a node of the tree. The host supplies the
variable types, scope extension and capture-avoiding renaming, including
a lift across zero new slots.

One algebra combines words by list append. The other builds a first-order
expression using projections and a binary call. Each takes the first
child of a binding and feeds its result to the second. The first fold
uses actual input values. The second starts from two symbolic projections.
This distinction matters. The earlier pilot evaluated its scoped input
before compiling the consumer. Here one translation works for every pair.

The relation chosen in the file says that evaluating the symbolic result
at a fixed pair gives the direct word. The generic
[transfer theorem](../../../Examples/ScopeLibrary.lean) compares actions
on arbitrary small carriers under a supplied relation. For each child
its hypothesis covers every pair of related fresh assignments. This
allows the two interpretations to pass different representations of
the local value. The binder proof uses the first child's guarantee
to instantiate the second child's hypothesis. The zero-slot assignment
uses a constant whose value is never read. The proof for that assignment
uses the first projection. The case with a fresh slot must use the
computed value. No general parametricity or substitution principle for
the reader is assumed.

The [first-order body](../../../Examples/AssignmentLibrary.lean)
already has binary calls. The host adapter gives one such symbol an
arbitrary binary meaning, reusing the
[stack compiler](../../../Applications/Stack/Machine.lean) and its
arbitrary-tail theorem. The author chooses append. A single instruction
can therefore perform list work proportional to the length of the left
word. The compiler inlines the binding. The listing has four append
calls although the source has three concatenations. No sharing, resource
theorem or inverse reconstruction of binders follows.

## Why these interfaces

Three agents in fresh contexts inspected the
[brief](../../../experiments/expressions/scope/brief.md) independently
before implementation. See the
[contract](../../../experiments/expressions/scope/contract.md),
[author](../../../experiments/expressions/scope/author.md) and
[alternatives](../../../experiments/expressions/scope/alternatives.md)
reports and the [decision](../../../experiments/expressions/scope/synthesis.md).
They used source inspection. They provide neither independent human
experience nor evidence of diversity across models.

The [document project](edit-language.md) and its suffix target could
already select a field and append literals. Every component of that
restricted representation selects one input and adds a fixed suffix.
On two empty inputs, concatenation forces the suffix to be empty.
Whichever projection is selected, supplying a nonempty word only to the
other projection refutes it. The new project reuses the
[binding experiment](bindings.md) and changes the available primitive.
Neither the reader nor the stack instruction grammar changed.

[Direct Lean](../../../experiments/expressions/scope/Direct.lean)
uses an indexed tree with an optional variable for the new slot.
[The comparison](../../../experiments/expressions/scope/Compare.lean)
proves compatibility with encoding for every such tree and every
binary operation, accounting for weakening. Specializing it gives
the same word, the same first-order term and the same stack result.
The selected authored tree is definitionally the encoding of the
direct sample. This proves agreement on the image. It does not
require a decoding theorem about arbitrary author text.

[Higher-order authoring](../../../experiments/expressions/scope/higher.forms)
passes the binder as a function and uses ordinary parameters to name
the two locals. Its [checked client](../../../experiments/expressions/scope/HigherCheck.lean)
recovers the same code and execution for the selected program. The
proof reduces the specific expression. It gives neither a general
theorem about all inhabitants of this type nor an inspectable scope
tree. The direct route and this alternative can each run independently
of the raw scope traversal.

## Replay

Run the controls from the same shell.

```sh
bash experiments/expressions/scope/replay.sh
```

In a temporary copy the rehearsal supplies t at the wrong depth by
removing the lift in `finish`. The diagnostic maps the first generated
Lean error to the start of that declaration. Replacing the lifted t
by u passes the scope check and invalidates `checked` instead.
The proof of `visible_compiled` separates those executions. Restoring the
original file recovers the run. The replay also rejects a changed
proof reference in generated code and a stale translation after a
whitespace edit. These checks use byte comparison against a fresh
translation by the same reader.

The first unchecked connection is already in parsing and name resolution.
The [reader](../../../scripts/forms.py) associates each `use` name with
a reference under `SquareKit.Author`, binds parameters in sequence in a
local environment and adds each new `user_` declaration only after its
definition. Lean checks the resulting references. A closed `compute`
uses `decide +kernel`. No theorem establishes that the environment
implements an independently specified lookup on the input bytes.

Lean also accepts the consistently renamed proof on its own. To check
this distinction set `out` to the evidence directory from the replay
and run `lake env lean -EhasSorry -j1 "$out/wrong.lean"`. The change
preserves typing and the embedded source bytes. It violates the reader's
choice of declaration names. Byte replay detects that mismatch, while a
bug reproduced by the same translator could pass. The independently
written tree and formula check the selected meaning. We still lack a
checked connection from source text to those terms for the fragment
as a whole.

A stronger fault redirects x to y in both the generated sample and
its expected answer. The source marker stays fixed. All generated
proofs still check, including `user_checked`. With 0 and 1 the
result becomes 11111. The independent `same_tree` equality fails.
To reproduce, keep `out` from the replay and run this in a shell with
the same imports. This simulates a faulty translation before rebuilding
the comparison. Exact replay with the original reader would reject the
changed file.

```sh
bad=$(mktemp -d)
sed -e '/^  /s/user_xref/user_yref/g' -e '/^def user_answer /{n;s/user_x/user_y/g;}' \
  "$out/Project.lean" >"$bad/Project.lean"
cp "$out"/{Direct.olean,Compare.lean} "$bad/"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean -EhasSorry -j1 -o Project.olean Project.lean >Project.log
  if lean -EhasSorry -j1 Compare.lean >Compare.log; then exit 1; fi
  grep -A6 "error:" Compare.log
' _ "$bad"
```

## A change selected after the freeze

Run the second project separately. Reader outputs share a namespace
and define the same source marker, so they cannot simply be imported
together.

```sh
bash experiments/expressions/scope/challenge/replay.sh
```

Under the [protocol](../../../experiments/expressions/scope/challenge/protocol.md)
a fresh [setter](../../../experiments/expressions/scope/challenge/setter.md)
fixed the [request](../../../experiments/expressions/scope/challenge/request.md)
and [independent calculation](../../../experiments/expressions/scope/challenge/Reference.lean)
after the baseline checks. Two fresh agents received the request and
their respective baselines. They worked separately by instruction in
the same checkout. Their [forms](../../../experiments/expressions/scope/challenge/forms.md)
and [Lean](../../../experiments/expressions/scope/challenge/lean.md)
reports record how they worked. The Lean command here uses the published
path. I checked the frozen files by hash, kept both submissions intact
and supplied the [comparison](../../../experiments/expressions/scope/challenge/Agreement.lean)
and replay. Neither author requested help or reported a failed revision.

The setter and both authors used fresh Codex contexts in the same
Nix development environment on 14 December 2026, with prebuilt imports
and Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc).
The task imposed no time or token limit. The repository default was
`gpt-6.3-astra`. Per-agent model versions, reasoning settings, platform
limits and token totals are unavailable in the retained trial records.
Each author had project guidance, local documentation, the permitted
files and standard development tools. The protocol excluded outside
assistance. These results describe this pair of attempts only.

A local now runs its body twice. It passes the first result as the new
local on the second pass, then concatenates the two outputs. In
`let t = x in let u = y in u ++ t`, the inner binding at t gives
`B(t) = (y ++ t) ++ ((y ++ t) ++ t)`. The answer is `B(x) ++ B(B(x))`.
Reversing just this final append preserves lengths and bit counts.
At 0 and 0 both orders give 22 zeros. At 0 and 1 the correct answer
starts with 10 and the reversed one with 11.

* [The revised author](../../../experiments/expressions/scope/challenge/after.forms)
  uses the relation on the first body results to apply the same child
  hypothesis again. The operation and its local proof changed. The
  statements and proofs of `translated` and `verified` survived verbatim.
* [The revised Lean author](../../../experiments/expressions/scope/challenge/AfterDirect.lean)
  changes the recursive interpreter and the binder case of the
  induction. The general execution proof also survives verbatim.
* Each changed version proves preservation for its entire grammar.
  For the new sample, `Trial.code` equates the lowered terms and
  `Trial.compiled` relates both runs to the setter's calculation for
  all inputs and tails. The replay also evaluates both machines on
  both tests with 11 underneath. The all-tree comparison between the
  two representations above applies to the original semantics.

## Costs and decision

One local run with built imports, one Lean thread and fresh output files
gave these sizes and wall times. Emit uses `scripts/forms.py emit`.
Explicit replay regenerates and checks the text and prints proofs.
The last column measures a separate `lean -EhasSorry -j1 -o` invocation
including startup. The two checks overlap in work. Times exclude Lake
setup, the comparison modules and the cost of building the library.

| Version | Lines | Source bytes | Lean bytes | Emit seconds | Explicit replay seconds | Object build seconds |
|---|---:|---:|---:|---:|---:|---:|
| Lean | 59 | 2050 | 2050 | — | — | 1.20 |
| Scoped | 104 | 6486 | 36989 | 0.023 | 1.82 | 1.48 |
| Function | 15 | 903 | 5298 | 0.022 | 1.65 | 1.44 |
| Changed Lean | 80 | 2803 | 2803 | — | — | 1.48 |
| Changed scoped | 125 | 7564 | 42637 | 0.027 | 2.09 | 1.82 |

With warm imports the full launcher took 8.18 seconds on 0 and 1.
Reusing the built modules took 1.82 seconds including Lake startup
and gave byte-identical instructions, answer and saved word.
This skips proof replay and comparison builds. There is no requirement
to retain a cache. The direct Lean author reported about 42 seconds
through additional checks, the forms author about a minute through
checks. They measured different activities. The respective diffs add
30 and 29 lines and delete 9 and 8, including the changed example and
fault controls. The old sample and its answer are superseded in both
revisions. The baseline keeps its clients independently runnable.
There is no demonstrated overall productivity win.

Charge 61 new Lean lines and an import for the shared library. The
target adapter fixes two inputs and one binary symbol. The relational
induction works with any supported binding signature and relation on
small carriers. Neither part changed during the trial. Both paths
depend on the existing word and stack definitions. The reader path
also depends on the exposed names, Lean elaboration, finite slots,
host recursion over raw syntax and explicit proof combinators.
Named unused arguments produce Lean warnings. The comparison proofs,
runner and diagnostics are additional host work specific to this study.
The ability to apply a body twice follows from the mathematics of the
child hypothesis. Having to spell out both results and their relation,
and the difficulty of combining generated files, are interface costs.

Keep the relational induction and open target as library options.
Choose a direct indexed datatype when custom recursive analysis matters,
or functions when only one program needs a meaning. This example gives
no reason to fix a primitive notion of model or preservation. Next test
the source correspondence separately and ask an author to develop
mathematics with reusable consequences beyond compilation.

For incremental work, a change of action can invalidate lowering even
when slot resolution and the program text stay fixed. Conversely,
changing runtime words leaves the open code intact. A repeated output
on one input is a poor reuse criterion. The ordinary route above needs
neither edit tracking nor repair evidence.
