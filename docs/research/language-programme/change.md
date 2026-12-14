# Changing a history observation after the interface is frozen

[Issue #974](https://github.com/VladimirMarko/conaled/issues/974)
compared two fresh authors changing the meaning of private and public
events. **Keep ordinary author expressions for observations built from
existing queue operations.** Both authors changed two definitions,
kept the same simulation proof and passed the independent all-input
comparison. Keep direct Lean available for specifying and checking
what an update means. This trial gives no reason to add a core feature.

## The trial

We froze the [protocol](../../../experiments/expressions/observation-trial/brief.md),
the [setter brief](../../../experiments/expressions/observation-trial/setter.md),
the [contract](../../../experiments/expressions/observation-trial/Contract.lean)
and the [submission checks](../../../experiments/expressions/observation-trial/Submitted.lean)
before assignment. The baseline was
`b4266afd026bb4c645407ed81a58d3c2d68d940c`, after the
[observation](observation.md) and [scoped](scoped.md) comparisons.
The subsequent compiler work left the inputs unchanged.

Three fresh contexts received different assignments. The
[setter](../../../experiments/expressions/observation-trial/contract/report.md)
chose an order-sensitive change, checked feasibility and supplied a
[list specification](../../../experiments/expressions/observation-trial/contract/Reference.lean).
The [Lean author](../../../experiments/expressions/observation-trial/lean/report.md)
and the [expression author](../../../experiments/expressions/observation-trial/forms/report.md)
first swapped the colors of recorded events. After both passed practice,
including the [all-input comparison](../../../experiments/expressions/observation-trial/Practice.lean),
we released only the [change statement](../../../experiments/expressions/observation-trial/change.md).

* A private event removes the oldest bit if present and appends red.
* A public event preserves the word and appends red followed by blue.

The Lean author [used list operations](../../../experiments/expressions/observation-trial/lean/change.lean.txt).
The expression author [selected the existing deletion command](../../../experiments/expressions/observation-trial/forms/change.forms)
and composed it with insertion. The head command runs first. On an
empty word, deleting first leaves the new red bit intact. The setter's
[separate feasibility test](../../../experiments/expressions/observation-trial/contract/Feasible.lean)
checks the same queue route against list operations.

No author saw the other answer or the setter's reference before
submitting. The reports were saved independently. The participants
shared the same public examples and some inherited coordination
context. No model diversity or independence from those examples is
assumed. The change was held out. The proof pattern was public.

## What the examples missed

Both authors chose red then blue versus blue alone, already present
in the practice materials. Both histories look like blue after hiding.
The change yields red-red-blue versus red-blue. That distinction
survives even if deletion is omitted entirely. The only private event
in the pair occurs on empty input. The setter's [negative control](../../../experiments/expressions/observation-trial/contract/Negative.lean)
also shows that practice can separate another pair while getting
both new updates wrong.

The [independent checks](../../../experiments/expressions/observation-trial/Final.lean)
therefore compare both functions on **every** word. Private agreement
holds by reflexivity. The public proof uses list induction and the
same code for both authors. The checks confirm the missed deletion
and exercise a nonempty deletion suggested in the Lean report.
Blue-red-blue and blue-blue produce blue-red-red-blue and
red-blue-red-blue respectively.

The simulation ranges over every small answer type, choice operation,
failure answer, generated computation and relation closed under the
specified updates. Each author supplied all six formation cases,
using existing choice and sequencing lemmas. The two event cases call
the respective closure hypotheses. Their bodies never inspect the
updates. This explains why the entire proof survived the change.

The coordinator supplied a further argument. Relate a full history to
the result of folding the prescribed updates from empty. Appending one
event preserves that relation. The simulation and the previous fold
representation then identify the actual ordered list of successes,
including order, repetitions and result bits, at the collection
instance. Substituting the independently proved handler equalities
gives `exact_change`. This proof checks the generated declarations.
The expression reader still determines how a source is read.

## Work and cost

Both authors started with the same generated baseline and explicit
statement. Each submitted four definitions and one proof, no helpers
or new exports. Both stages passed on the first attempt without repair
advice. The Lean suffix uses two local abbreviations. The expression
proof spells out the continuation and history binders. The additional
`use pop` selects a previously available export.

| Author | Practice lines / bytes | Change lines / bytes | Lines removed / added | Practice setup and editing | Change reading and editing |
|---|---:|---:|---:|---:|---:|
| Lean | 28 / 1231 | 28 / 1258 | 2 / 2 | 25 s | 5 s |
| Expressions | 22 / 1464 | 23 / 1522 | 2 / 3 | about 27 s | about 9 s |

These are the authors' clock samples. Initial onboarding and brief
reading preceded them. Each author check took about seven seconds
including shell setup and six modules. The two practice submissions
are preserved as [Lean](../../../experiments/expressions/observation-trial/lean/practice.lean.txt)
and [expressions](../../../experiments/expressions/observation-trial/forms/practice.forms).
The setter separately repaired a remaining reflexive goal after an
append rewrite. The coordinator supplied the checker, reference
comparison, negative controls and replay. None of that preparation
is included in the author edit times.

A separate serial replay used one fresh Lean process per assembled
`Expanded` module with existing imports, one worker and the profiler
at threshold zero. Checking is the sum of reported type checking
times. Wall includes importing and printing. Emission is a separate
Python process for the whole input. Lean suffixes were concatenated
to the already emitted baseline.

| Module | Emission ms | Checking ms | Wall seconds | Import ms | Peak MiB |
|---|---:|---:|---:|---:|---:|
| Shared baseline | 22.9 | 5.1 | 1.36 | 903 | 3825 |
| Lean practice | — | 5.8 | 1.39 | 907 | 3827 |
| Expression practice | 25.4 | 5.4 | 1.42 | 922 | 3828 |
| Expression change | 23.5 | 5.4 | 1.40 | 905 | 3827 |
| Lean change | — | 5.6 | 1.39 | 905 | 3828 |

One run per version cannot rank small timing differences. Preserve the
loop for changes expressible by fixed queue edits. A harder question
is whether an author can observe an existing bit and use it to choose
a new output, or prove a new law about the updates. Neither was needed
here. Supplying the common simulation as a library theorem could save
the initial six-case proof but would change the task.

[The inspection experiment](front.md) now checks the oldest-bit update
and its laws, retaining both simulation proofs from this trial.

## Replay

Run in Bash from the project shell. Each suffix gets a fresh directory.
The setter's emitted feasibility fragment is checked with the changed
answers. Inspect the [probe input](../../../experiments/expressions/observation-trial/contract/feasible.forms)
for the two operations.

```bash
set -eu
lake build Examples.ExpressionLibrary
d=experiments/expressions/observation-trial
p=experiments/expressions/histories
root=$(mktemp -d)
echo "$root"
cat "$p/author/trial.forms" "$p/extension.forms" >"$root/Expanded.forms"
python3 scripts/forms.py emit "$root/Expanded.forms" >"$root/Expanded.lean"
for arm in lean forms; do
  for stage in practice change; do
    out="$root/$arm-$stage"
    mkdir "$out"
    cp "$p/alternatives/Branches.lean" "$p"/{Bridge,Correspondence}.lean "$out/"
    cp "$d"/{Contract,Submitted}.lean "$out/"
    if test "$arm" = forms; then
      cat "$root/Expanded.forms" "$d/forms/$stage.forms" >"$out/Expanded.forms"
      python3 scripts/forms.py emit "$out/Expanded.forms" >"$out/Expanded.lean"
      python3 scripts/forms.py replay "$out/Expanded.forms" "$out/Expanded.lean"
    else
      cat "$root/Expanded.lean" "$d/lean/$stage.lean.txt" >"$out/Expanded.lean"
    fi
    modules=(Expanded Branches Bridge Correspondence Contract Submitted)
    if test "$stage" = practice; then
      cp "$d/Practice.lean" "$out/"
      modules+=(Practice)
    else
      cp "$d/contract"/{Reference,Negative,Feasible}.lean "$d/Final.lean" "$out/"
      modules+=(Reference Negative Feasible Final)
    fi
    lake env bash -eu -c '
      export LEAN_PATH="$1:$LEAN_PATH"
      cd "$1"
      shift
      for m in "$@"; do
        lean -EhasSorry -j1 -o "$m.olean" "$m.lean"
      done
    ' _ "$out" "${modules[@]}"
  done
done
```
