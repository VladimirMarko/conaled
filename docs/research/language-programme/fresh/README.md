# Building a binding language from a small starting library

An author wrote a new language, two interpretations, an agreement
proof for **all open terms** and a runnable entry in the project
language. A second operation changed the local context in both
branches. The same induction principle and the original selected
program still worked. Neither stage needed a new Lean provider.

Keep this library available for finite binding syntax. The trial
supports an explicit induction helper and a worked example of changing
valuations under a binder. It gives no reason to add these particular
word operations to the core. Keep direct datatypes available too. The
shortest initial interpreter used one, with a separate bridge when
substitution was needed. The trial leaves open what help authors need
for dependent target carriers or for computations with effects.

## The experiment

The [prior project comparison](../projects/README.md) supplied much
of the mathematics before asking for a new operation. Here the
[planning brief](brief.md) and three assessments of
[contracts](contract.md), [tools](implementation.md) and
[alternatives](alternative.md) led to a [smaller starting point](decision.md).
The [boundary](boundary.md) contained a general binding library, an
entry type, existing word codecs and an echo example. No syntax,
semantic action, correctness template or adapter for this task was
supplied. The project route can name imported declarations through
library forms without opening the larger expression library.

The authors used the same inputs at `dcf1aa82`. The 16 repository
modules behind [Starter](../../../../experiments/expressions/fresh/kit/Starter.lean)
are only part of the environment. They load substantial Lean and
Mathlib support. The import check also runs on a deliberately larger
echo project. Both echo projects print apple. The check rejects the
extra import even though the selected entry has no use for it.

A separate setter supplied [Two peels](request.md), an
[extension](change.md) and [held-out cases](probes.md) after the
freeze. The setter committed to the bytes of all three before
authoring began. The [author brief](author-brief.md) gave each author
one role. Each worked in a private directory. I saved each initial
submission before releasing the extension, then saved all three
revisions before consulting the held-out cases. No author requested
extra help. The authors shared earlier coordination context and the
starting decision. These are three independent constructions by
agents, with no claim about typical human effort or the minimum
possible library.

The original reports below include commands and filenames in private
trial directories. Use the portable replay below to repeat the checks.
The [brief](brief.md) originally sat beside the
[draw and stream comparison](../projects/README.md). Its relative
README link now leads here. The sources preserve the author's
`cutChecked`, the coordinator's frozen reference proof `noneFound`
and a trailing blank line in the initial Peel file. These details affect the recorded source sizes and
replay comparisons. Use the repository naming conventions for new work.

| Route | Initial assessment | After extension |
|---|---|---|
| Ordinary Lean using the shared syntax | [Derivations and evaluation](ordinary-initial.md) | [Prefix decomposition](ordinary-change.md) |
| Author project | [Two algebras](project-initial.md) | [Different branch scopes](project-change.md) |
| Direct datatype | [Prefix functions and a translation](alternative-initial.md) | [Scanner and open counterexample](alternative-change.md) |

One correction to the original [prefix decomposition report](ordinary-change.md)
matters for reproducing the counterexample. For inputs `01` and `10`,
cutting at the second delimiter gives `01001`. The report transcribes
it as `01011`. [`CutChecks.reject_second`](../../../../experiments/expressions/fresh/change/CutChecks.lean)
rejects `01001` against the required first-cut result `00101`.

## What each route buys

* [Ordinary Lean](../../../../experiments/expressions/fresh/change/Peel.lean)
  gives an inductive evaluation judgment. Soundness follows by induction on a
  derivation. Completeness follows by induction on the term at varying
  variable types. The shared substitution theorem then applies to the
  judgment. An unbound child still requires lifting through a context
  extended by zero slots. A numeral failed to elaborate until the author
  gave its finite index type explicitly.
* The [project](../../../../experiments/expressions/fresh/change/Peel.forms)
  interprets terms as words and also as functions that prefix an arbitrary
  suffix. It proves the relation on every suffix, including under changed
  assignments. The weakest tempting test, agreement on the empty suffix,
  fails under concatenation because a function can discard its suffix.
  Both interpretations share a scoped fold and a slot convention. The
  separate pair equation tests that convention on the selected program.
  Passing both cases explicitly to the Lean recursor failed. The
  [explicit induction principle](../../../../experiments/expressions/fresh/initial/Elim.forms)
  leaves the cases unapplied and uses the expected type to expose the
  context arguments. The helper survived unchanged.
* The [direct datatype](../../../../experiments/expressions/fresh/change/Alternative.lean)
  gives local variables names in a sum type. It requires its own recursion
  and induction. Its [translation](../../../../experiments/expressions/fresh/change/Bridge.lean)
  preserves meaning for related valuations and makes the shared substitution
  law available. The separate Alt.forms route packages these Lean
  definitions. Count it as a deployment control.

## What the output can hide

The first published examples miss a term that drops the inner tail.
On 011 and 0 it gives 01011 instead of 101011. A proof against its own
source can still succeed. The [comparison](../../../../experiments/expressions/fresh/initial/Agreement.lean)
checks each of the three implementations through the installed entry
against the meaning written independently before the initial trial,
for every pair of words. The extension also
[checks all three](../../../../experiments/expressions/fresh/change/Result.lean).
It covers both absence of a delimiter and every possible first split,
including further delimiters in the suffix.

Even an equation on all pairs cannot recover the syntax of the requested
failure branch. If the concatenated subject contains no one bit, then
both the subject and x are strings of zeros. Their concatenations commute.
[Two different programs](../../../../experiments/expressions/fresh/change/CutControls.lean)
therefore agree on every input. I checked the requested order in the
sources and ran a [separate open use](../../../../experiments/expressions/fresh/change/OpenProbe.lean)
through the three interpretations. Inspect just y when x is 1 and y is
0. The failure binding followed by x gives 01. Reversing that order gives
10. Preserve program choices separately where they matter.

## What the counts include

These are lines including imports, blanks, proofs and local examples
in the named files. The routes supply different evidence. The counts
describe effort that moved between files, without ranking productivity.

| Source | Initial | Extended |
|---|---:|---:|
| Ordinary language, judgment, evaluator and clients in Peel.lean | 195 | 367 |
| Project language and entry proofs in Elim.forms and Peel.forms | 229 | 318 |
| Direct language in Alternative.lean with Split.lean when added | 99 | 242 |
| Optional translation and substitution client in Bridge.lean | 87 | 136 |
| Optional project packaging of the direct language in Alt.forms | 9 | 14 |

The project used 54 distinct library declarations initially and 66
after the change. Its 89 net new lines reflect 114 additions and 25
deletions. Changing the tag type from Bool to Option Bool required
changes in the operation dispatch. Old constructor clients rechecked.
Existing values of the old raw type would need a separate embedding.
The general proof still relies on Lean for dependent elaboration,
conversion and checking. The host also translates and executes the
project. The ordinary and direct submissions supplied additional
substitution results.

Charge the following separately. The common starter took 28 lines,
its extraction script 13, the echo clients 21 together and the
inventory tool 29. The project author's downstream installation
checks took 37 lines and another 48 for the extension. The coordinator's
original reference and comparison took 74 lines. The extension added
123 lines of reference, connection proofs and the separate open check.
The shared held-out driver took 37. The reports detail other tests,
attempts and repairs. These counts exclude generated code, historical
library development, assessor time and the cost of building dependencies.

## Replay

From the repository root in the development environment run

```sh
d=experiments/expressions/fresh
bash "$d/kit/check.sh"
bash "$d/replay.sh" initial
bash "$d/replay.sh" change
```

The second and third commands use the prebuilt library, create fresh
directories and report their paths. The extension overlays changed files
on the initial sources. For each stage the script regenerates Starter
and compares it to the frozen file, generates both projects, checks
theorems, inventories imports and logical dependencies by entry, and
runs the held-out cases on the actual parse, execute and display fields.
It compares all five selected declaration names with the installed fields.
Each entry must pass 17 pairs and reject four malformed requests.
It exercises each route through a command. It then regenerates the
five rejected submissions from the two stages, checking for type errors
in the generated module. Run an ordinary client
without the project translator using the evidence directory as D.

```sh
lake env bash -c 'cd "$1" && export LEAN_PATH="$PWD:$LEAN_PATH" && lean --run Runner.lean 011 0' _ "$D"
```

The inventory rejected my first extension replay because I had omitted
the direct author's new scanner module. The current check allows Split
only for that submission and its deployment control. This inventory
records dependencies under the installed toolchain. It cannot establish
artifact authenticity, prove the translator correct or say what a
participant may previously have read.

## Next decision

Try the explicit induction lemma and a valuation extension helper on
an unfamiliar signature with an independently chosen target carrier.
Measure first successful proof, author-written adapters and remaining
operation laws against the same starter. Test a separately compiled
old client by mapping its raw terms into an extended signature. Distinguish
that guarantee from recompiling an unchanged source. Decide which helpers
to publish after those tests.
