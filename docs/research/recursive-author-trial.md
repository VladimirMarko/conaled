# Which recursive proofs did authors have to write?

For [#1462](https://github.com/VladimirMarko/conaled/issues/1462), all four
authors solved their assigned problem. **Keep the seeded clock as a library
specialization for further use.** It removed the need to connect a guarded
equation to the executor by hand. The strongest unexpected result came from
the direct Lean arm. That author found a reusable transformation for adding
an audit counter to a whole class of recursive programs.

## Design and limits

Two pairs of fresh agent sessions received [matched briefs](../../experiments/recursive-authors/Tasks.md).
One author per pair used the published [partial loop](recursive-execution.md)
and [schedules](recursive-schedules.md). The other also received
[Forms](../../experiments/recursive-authors/Forms.lean), a Lean prototype
of a loop with named fields, a seeded clock and a paired fold theorem.
These are executable elaborations into existing definitions. We tested no
parser or new type inference engine.

I wrote and checked the interface before choosing the two definitions.
I froze the [protocol](../../experiments/recursive-authors/Protocol.md)
and interface, then added the briefs to the
[manifest](../../experiments/recursive-authors/Freeze.sha256) before dispatch.
I knew the task families during preparation and selected the tasks myself.
The definitions were held out from the authors. They had the worked
countdown, search, tree and clock examples for reference. Each had a private
directory and the same eight-check allowance. The protocol prohibited
coaching and access to other submissions. A, B and C started together, D after
B finished. The folders were separate by instruction on a shared host.
No communication between authors was requested or reported.

The host supplied fresh contexts. We requested no model or effort overrides.
Exact per-author model build, effort, token use and prior training exposure
were unavailable. The limit applied to compiler invocations. Edits between
checks and thinking time were unmeasured. One agent per cell cannot estimate
a productivity effect for agents generally or for human programmers.

| Author and checked source | Task | Lean checks | Final nonblank lines |
|---|---|---:|---:|
| [A · direct](../../experiments/recursive-authors/A.lean) | Meter | 2 | 83 |
| [B · forms](../../experiments/recursive-authors/B.lean) | Meter | 1 | 65 |
| [C · direct](../../experiments/recursive-authors/C.lean) | Clock and branches | 1 | 76 |
| [D · forms](../../experiments/recursive-authors/D.lean) | Clock and branches | 1 | 64 |

Counts include imports, comments, proofs and examples. Forms adds 52
nonblank lines of preparation, checked in one compilation. Thus the two
candidate callers together used 30 fewer lines, less than this one-time
outlay. The direct authors also built reusable material. Existing library
development, the briefs, evidence collection and my post-trial comparison
are outside those counts. A's first rewrite passed a value where Lean
expected an equation. Definitional equality sufficed after reassociation.
The [attempts and notes](../../experiments/recursive-authors/Evidence.md)
preserve the failure and the submitted sources by hash. Nothing in that
diagnostic identifies a limitation of recursive binding.

## Metered traversal

Start with two units remaining and charge five. At rate three, the fixed
increment yields eleven. Adding the old remaining count to the rate instead
gives fourteen. The second tick reaches zero and the third returns. Without
permission even a zero count stays pending. Both authors proved the charge
against a recurrence independent of execution and proved suspension for
every budget when disabled. Both used the existing least-solution adequacy
theorem. Neither had to prove continuity or supply a global decreasing rank.
The positive bound still took induction on remaining work. The negative case
took induction on budget.

A mapped an arbitrary natural-result decision tree to one carrying a
counter, including branch-specific input types. An induction shows that
erasing it commutes with a decision. The existing transport and cuts laws
finish the proof. B gave a record with stop, answer and recurrence fields
and delegated the audited loop to the original one. The three obligations
of `Loop.move` then held by reflexivity. Both arguments accommodate either
increment without changing a general proof. A's transformation also works
on trees outside the record form. B's approach requires total fields even
for unreachable cases.

After the trial I [compared the programs](../../experiments/recursive-authors/Comparison.lean)
using the one-step transport law. They agree at every budget, for arbitrary
initial registers, permits and increments. Even the suspended audit counters
agree before projection. Erasure alone could conceal a missed increment.

## Delayed equations and branching

The clock starts at (2,5) and advances by (x,y) ↦ (y+1,x+y).
At index three the two coordinate systems give (14,21) and (21,14).
Both authors supplied the changed seed and transition and proved the
swap equation. Both refuted unguarded substitution at index zero.
C composed guarded cons with causality, then used uniqueness to identify
iteration with the solution once for both clocks. D obtained guardedness
and delivery by projecting the corresponding clock theorems. Neither
interface derived the change of coordinates.

Mirroring an asymmetric digit tree alone changes 123 to 51. Reversing the
combining operation at every fork restores 123 on both execution schedules.
Each author proved this by structural induction for every operation, with
no commutativity assumption. C rewrote with two existing return theorems.
D rewrote once after applying `foldBoth`. The paired theorem saves little
and leaves the entire mirror argument to the caller. The post-trial checks
compare authors at every clock index and compare tree answers separately
for each schedule. Postfix and dynamic residuals have different types.

## Decisions for #109, #900 and #36

* **Recursive binding.** Retain the decision tree as the general interface.
  Keep the three-field loop experimental. Test a structural instrumentation
  pass on another result type before preferring the record for auditing.
  Keep the two branching theorems independently available.
* **Guarded definitions.** Reuse the seeded one-step clock pattern for
  explicit delayed recurrences. The evidence supports packaging its
  guardedness and delivery proof. It does not establish automatic admission
  of arbitrary mutually recursive equations. The prototype remains isolated.
* **Inference.** Authors chose the registers, branch tests and dependencies
  of the answer and next state. [PartialLoop.compile](../../SquareKit/PartialLoop.lean)
  generates code from the supplied tree and continuations. Independently,
  `operator` proves continuity of the semantic functional for any total
  decision function. The library theorems `finite` and `adequate` connect
  this least meaning to execution. The authors still proved the particular
  charge, suspension and representation laws. Field projections reduced
  by definition in B. Keep selection and termination claims visible. Defer
  new inference rules and syntax. A useful next trial would change the loop
  representation so commutation requires a proof beyond reflexivity.

The frozen prototype retains the original theorem names `Clock.atTick`
and `foldBoth` for replay. Use `Clock.at_tick` and `fold_both` under the
library naming convention if these proofs move into the library.

## Replay

Use the repository development shell on the published revision. The six
standalone modules are outside the production import graph. Build their
dependencies first. The scratch directory below holds the inventory, modules
and audit. Only the entry import of ProofAudit changes.

~~~sh
set -eu
lake build Examples.JointExecution Examples.BranchExecution
work=$(mktemp -d)
mkdir "$work/scripts"
cp scripts/project_sources.py "$work/scripts/"
sed '1cimport Comparison' ProofAudit.lean > "$work/ProofAudit.lean"
(cd experiments/recursive-authors && sha256sum -c Freeze.sha256)
cp experiments/recursive-authors/*.lean "$work/"
lake env bash -eu -s "$work" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
for mod in Forms A B C D Comparison ProofAudit; do
  lean -DwarningAsError=true -EhasSorry -o "$mod.olean" "$mod.lean"
done
RUN
~~~

The standalone audit covered 160 logical declarations, including 73 theorem
declarations, with only the permitted foundational axioms. The comparison
was written after submission. Its first draft incorrectly compared the two
different control types directly and rewrote through an unreduced seed.
Matching each schedule with its counterpart and exposing the seeds repaired
those mistakes. These were evaluator errors, outside the author checks.
