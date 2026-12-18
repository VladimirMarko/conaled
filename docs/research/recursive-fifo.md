# Changing the accounts of a recursive queue

[Trial #1468](https://github.com/VladimirMarko/conaled/issues/1468) asks what
happens when the representation square in the [previous trial](recursive-author-trial.md)
needs a proof beyond reflexivity. **Both interfaces worked. Keep the decision
tree as the general interface and the named loop as an optional experiment.**
Both authors needed the same conservation law. The named loop separated it
from stopping and returning, while the decision tree used one case split
for all three.

## One tick and its meaning

A policy either retires the oldest integer x or schedules a new integer y
at the back. In either case earn x. An empty queue returns the accumulated
earnings on the next tick. The reference can use signed charges. No
positivity or termination assumption is necessary.

The second implementation has a [symmetric queue](../../Applications/Sequences/Symmetric/Core.lean)
q and a credit c. Write V(q) for the front followed by the reversed rear.
Decode to the ordered list V(q) and earnings c − sum(V(q)). Initialize
credit to earnings plus the sum of pending jobs. Removing x changes no
credit. Inserting y adds y to credit.

~~~text
(q,c) ─────────── one packed decision ───────► return r or (q′,c′)
  │ decode                                         │ id ⊕ decode
  ▼                                                ▼
(V(q),earnings) ── one list decision ────────► return r or (jobs′,earnings′)
~~~

If V(q) = x :: xs and t = sum(xs), the reference earns
c − (x + t) + x = c − t. On retirement the decoded credit is c − t.
On reinsertion it is (c + y) − (t + y) = c − t. For this second equality
to describe the intended state, the queue view must be xs followed by y.
A sum alone forgets order. At empty, credit equals earnings.

The [shared input](../../experiments/recursive-fifo/QueueInput.lean)
bundles validity with the raw queue. It derives the peek, pop and push
equations from [symmetric_correct](../../Applications/Sequences/AbstractFIFO.lean)
and uses the conversion law for initialization. Both authors received
these lemmas. Neither packed loop computes the view or its sum while
stepping. Decoding and initial preparation can traverse the queue.

## Where errors show up

Take [2,5] with earnings zero and a policy that reinserts 3 only for 2.
The first step leaves [5,3]. Forgetting the credit increment keeps the
correct queue but decodes to −1 instead of 2. Putting 3 at the front
instead gives [3,5] and still finishes with 10. This is why we compare
suspended states at every budget.

| Ticks | Pending jobs | Credit | Decoded earnings | Observation |
|---:|---|---:|---:|---|
| 0 | [2,5] | 7 | 0 | Pending |
| 1 | [5,3] | 10 | 2 | Pending |
| 2 | [3] | 10 | 7 | Pending |
| 3 | [] | 10 | 10 | Pending |
| 4 | — | — | — | Return 10 |

[Direct](../../experiments/recursive-fifo/Direct.lean) proves a single
decision square and applies `cuts` and `transport`.
[Named](../../experiments/recursive-fifo/Named.lean) uses the unchanged
[Loop.move](../../experiments/recursive-authors/Forms.lean). It supplies
agreement on tests, output when stopped and recurrence when continuing.
The record requires a total recurrence even at empty, and the source
mentions peek in both the guard and recurrence. No runtime cost comparison
follows. Both use the append law for sums and integer arithmetic. Neither
needs a new continuity or termination proof for the general transport.

Both sessions theorems quantify over all policies, valid starts and lists
of budgets, including zero cuts. The step that observes empty is charged.
The [partial-loop library](../../SquareKit/PartialLoop.lean) supplies
adequacy independently of any global rank. Both authors transport the
same finite success witness in either direction and thus preserve membership
of each answer in the selected least meaning.

## Independent checks and composition

I wrote a [list recurrence](../../experiments/recursive-fifo/Comparison.lean)
outside the author assignments. It builds the pending suffix by appending
the policy's optional output as a list. It uses neither author's decisions.
After submission I checked both list bodies against it and derived equality
of decoded packed results for every tick count, then compared selected
answers. `switch` runs either packed program for m ticks and hands its
actual result or suspension to the other for n ticks. In both orders the
decoded observation agrees with m+n reference ticks. A step in each
implementation gives [3] and earnings 7 in the example.

`change_split` also relates different initial representations with the same
decoding. The checked example stores [2,5,4] with fronts [2] and [2,5].
Popping the first representation triggers rebalancing. Equality is required
only after decoding. For the policy that always reinserts x, the reference
preserves every nonzero queue length at every budget. Consequently neither
packed implementation has a selected answer on any nonempty input, even
when charges cancel. The finite examples alone would not establish this.

## Author evidence and decision

The [brief](../../experiments/recursive-fifo/Brief.md) and [hashes](../../experiments/recursive-fifo/Freeze.sha256)
fix the contract before dispatch. I chose the task, prepared the common
boundary and evaluated the results. Two fresh agent sessions had separate
directories, eight compiler invocations each and no coaching. Isolation was
by instruction on a shared host. No overrides were requested. Individual
model builds, reasoning budgets, prior training exposure and edits between
checks are unknown. The named arm also had the transitive imports of Forms.
This is one matched pair with no timing or human productivity estimate.

| Arm | Checks | Final nonblank lines | Additional observation |
|---|---:|---:|---|
| Direct | 3 | 85 | Explicit finite non-delivery proof for the perpetual singleton |
| Named | 1 | 80 | Executable faulty loop used as a negative control |

The [attempts and notes](../../experiments/recursive-fifo/Evidence.md) include
both failed submissions. Direct first lost the equation relating a case
split to the mapped result in the delivery example. A subsequent redundant
simplification failed the warnings policy. Neither failure concerned the
accounting proof. Counts include imports and examples. Shared preparation
added 25 nonblank lines for QueueInput, checked on the first compilation.
Named reused the existing 52-line Forms file, of which 20 nonblank lines
define the loop section including its variables. The evaluator's comparison
and replay are separate. The evaluator corrected an invalid rewrite with
an applied runner by factoring the iteration addition law.

**Language decision.** The new projection requires real arithmetic in both
arms. The five-line difference does not show a reduction in mathematical
obligations. Preserve explicit local squares and defer new syntax. The next
question is what happens when one rebalancing operation can suspend partway
through. A useful test would make each rear-cell transfer observable, allow
zero or more physical steps per logical transition and bound progress
without assuming completion. This trial charges an entire queue decision
as one tick.

## Replay

From the repository root in the development shell, run the following
standalone check. Only the import of the audit file changes. No production
module imports these trial submissions.

~~~sh
set -eu
lake build Applications.Sequences.AbstractFIFO Examples.JointExecution Examples.BranchExecution
work=$(mktemp -d)
mkdir "$work/scripts"
cp scripts/project_sources.py "$work/scripts/"
sed '1cimport Comparison' ProofAudit.lean > "$work/ProofAudit.lean"
(cd experiments/recursive-fifo && sha256sum -c Freeze.sha256)
cp experiments/recursive-authors/Forms.lean experiments/recursive-fifo/*.lean "$work/"
lake env bash -eu -s "$work" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
for mod in Forms QueueInput Direct Named Comparison ProofAudit; do
  lean -DwarningAsError=true -EhasSorry -o "$mod.olean" "$mod.lean"
done
RUN
~~~
