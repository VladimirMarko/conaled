# Two edits sharing one input

[One author file](edit-language.md) and [the direct
grammar](document-rows.md) originally computed exactly the same
functions. They left us a question. What happens when the author
wants a new constructor?

The [setter](../../../experiments/expressions/documents/splice/setter/report.md)
chose a splice. Give the **same incoming document** to each child.
Use the heading returned by the first and the body returned by the
second. This says nothing about timing or parallel execution.

## Why the printed answer is insufficient

Use the [chosen program](../../../experiments/expressions/documents/splice/change.md).
Copy the heading onto the body and append 1 to the heading in the
left child. Copy the body onto the heading and append 0 to the body
in the right child. A plausible failure is to take the second child's
input from the first child's output.

| Input heading and body | Required output | Second child fed the first output |
| --- | --- | --- |
| 10, 10 | 101, 100 | 101, 100 |
| 10, 01 | 101, 010 | 101, 100 |

Even the exact all-input equation for this example cannot identify
the requested tree. Dropping both copies preserves every final answer.
The [independent reference](../../../experiments/expressions/documents/splice/setter/Reference.lean)
also checks the opposite dependency with nested splices. It builds
the intended typed term directly from projections and two marks and
specifies the stack result with an arbitrary preserved tail.

## A former impossibility becomes possible

Splice a copy from the body with a copy from the heading. This
exchanges the fields. More generally, to realize a single row,
copy its origin into both fields and append its suffix to both.
Splicing two such programs realizes any pair of rows. The old
restriction on origin order disappears while the marker argument
still applies to a pair of rows. The same cheap observation now
identifies a larger family of functions. It still cannot certify
a source tree or count attempted writes.

[AllRows](../../../experiments/expressions/documents/splice/AllRows.lean)
proves this for both supplied languages. The original five-constructor
grammar and its converse remain available. The new claims live in
separate modules. [Clients](../../../experiments/expressions/documents/splice/Clients.lean)
counts writes in both branches and checks that removing both copies
really preserves the result. It also checks the direct author's
suggestion to splice after a prefix that changes both fields.

## What changed for the authors?

**Prefer direct Lean for repeated extensions of this grammar today.**
Keep testing the ordinary expression route. It let an author define a
sixth handler and prove the new law without a reader change, library
addition or privileged concept of interpretation. The preparation
for repeating that feat costs more on this evidence.

The [shared brief](../../../experiments/expressions/documents/splice/brief.md)
pinned revision `414c2f899b238a3c910224db5aa8e1f6cad5ba9f` and the
[setter instructions](../../../experiments/expressions/documents/splice/setter.md)
before three fresh contexts began. Both unchanged practice submissions
passed. The coordinator independently checked the old tree and stack
equation. The setter froze the change, reference and initial report
before disclosure. The authors received identical requests, up to
eight checks and thirty active minutes each, no implementation help
and no access to one another's submissions by agreement. The setter
also ran private feasibility checks. These are archival submissions
and reports, with their original file references and timing.

| Measure | [Lean report](../../../experiments/expressions/documents/splice/lean/report.md) | [Expression report](../../../experiments/expressions/documents/splice/forms/report.md) |
| --- | ---: | ---: |
| Physical lines including blanks | 185 → 210 | 155 → 198 |
| Inserted and deleted lines | 25 and 0 | 55 and 12 |
| Input bytes | 5,793 → 6,665 | 8,953 → 11,408 |
| Submitted checks after practice | 2 | 1 |
| Seconds from first reported reading to passing check | 28 | 42 |
| Single serial replay in seconds | 2.11 | 1.52 |

Timings are descriptive. The authors had prepared dependencies,
different representations and different familiarity risks. For the
serial replay the coordinator used the [checker](../../../experiments/expressions/documents/splice/check)
inside a prepared Lake environment with fresh output directories,
expressions first. This includes translation and one Lean process
for expressions versus three Lean processes for direct edits. It
excludes external clients and audit. No measured general advantage
in author productivity, model diversity or human performance follows.
The [Lean practice](../../../experiments/expressions/documents/splice/lean/practice.md)
and [expression practice](../../../experiments/expressions/documents/splice/forms/practice.md)
reports record exposure.
The coordinator requested `gpt-6.3-astra` at high reasoning effort
for both authors and the setter, each with fresh context. Actual
runtime builds, token accounting and any host overrides are unavailable.
All three used Lean 4.35.0 and the pinned repository shell.

The [Lean submission](../../../experiments/expressions/documents/splice/lean/Edits.lean)
adds a constructor, an action clause and one induction case. Its
[first attempt](../../../experiments/expressions/documents/splice/lean/first.patch)
had two type mismatches. Lean expected the equation for the whole
splice in place of the child equations. Inferring each projected
equality first fixed this. The [stack file](../../../experiments/expressions/documents/splice/lean/Stack.lean)
only adds the new run and its proof. The rows file did not change.

The [expression author](../../../experiments/expressions/documents/splice/forms/edit.forms)
had to edit even the constructors that ignore the extra argument.
The new operation itself is small. Projection of the two induction
hypotheses at the same initial rows proves preservation. But the
operation list also appears in the program type, constructor
applications and generation witnesses. Emitted Lean grew from 47,580
to 59,832 bytes including the input stamp, with unused binder warnings
rising from 13 to 19. Both authors reused the entire lowering and
stack correctness arguments.

Independent comparison adds cost. Neither author was asked to
maintain all external clients. The [readback proof](../../../experiments/expressions/documents/splice/Recover.lean)
required 12 lines inserted and four removed against the previous
version. The previous [term and run proofs](../../../experiments/expressions/documents/author/Equivalent.lean)
replayed verbatim. [Cross](../../../experiments/expressions/documents/splice/Cross.lean)
checks the trees, both splice laws, reference term and both actual
runs. Review has to trace the sixth argument through each binder
and witness in expressions and check exhaustive cases in Lean.
Old inductions and exchange exclusions cannot simply be imported.
No separate reviewer-time measurement is available.

Both routes rely on the selected imports and Lean's kernel for
proofs about the first-order semantics and the specified stack
machine. We checked dependencies with the project proof audit.
Printed `#eval` results also depend on Lean's executable evaluator
and the host runtime. The expression route additionally relies on
the unverified `scripts/forms.py` translator to encode author intent.
A byte comparison using the same translator checks reproducibility.
Recovering the exact tree and comparing operations and typed code
against the reference constrain this particular submission. There
is no general reader correctness theorem here. Both routes still
need someone to check that the reference captures the request.

The expression route passed first try. Its inspection cost and
the repeated changes to older operations are the reasons for the
bounded choice. Test [constructor evidence](https://github.com/VladimirMarko/conaled/issues/991)
and [extension without rewriting old proofs](https://github.com/VladimirMarko/conaled/issues/992).
Revisit the choice if these retain tree and semantic checks with
less recurring work. We have no evidence here for changing the
language core or migrating the original clients.

## Replay

Run in Bash from the repository root in the development environment.

```bash
set -eu
lake build Examples.ExpressionLibrary
d=experiments/expressions/documents/splice
out=$(mktemp -d)
cp "$d"/lean/*.lean "$d"/../rows/Rows.lean "$d"/setter/Reference.lean "$out/"
cp "$d"/*.lean "$d"/../author/Equivalent.lean "$out/"
python3 scripts/forms.py emit "$d/forms/edit.forms" > "$out/Authored.lean"
python3 scripts/forms.py replay "$d/forms/edit.forms" "$out/Authored.lean" --explicit >"$out/explicit.log"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for m in Edits Rows Stack Authored Reference Recover Equivalent AllRows Cross Clients; do
    lean -EhasSorry -j1 -o "$m.olean" "./$m.lean" >"$m.log" 2>&1 ||
      { tail -25 "$m.log"; exit 1; }
  done
  cat Cross.log
' _ "$out"
echo "Evidence in $out"
```

The first two results show both submissions at the public sample.
The third is the reference on unequal fields. Each preserves the
extra word 011. To reconstruct attempt one, copy the three direct
files to a fresh directory, then run
`patch Edits.lean < "$root/experiments/expressions/documents/splice/lean/first.patch"`
there with `root` set to the absolute repository path. Check the
result in isolation. The shared files used above matched the frozen
versions byte for byte at delivery.
