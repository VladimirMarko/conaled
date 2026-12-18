# Author checks and notes

The interface and procedure were hashed at Fri Dec 18 21:52:38 UTC 2026.
The briefs joined the manifest at Fri Dec 18 21:53:05 UTC 2026.
[Verify the freeze](Freeze.sha256) from this directory with
`sha256sum -c Freeze.sha256`. The protocol and relevant brief were
provided separately. Each author had the Lean source for GuardedStreams,
PartialLoop, SelectedFixedPoint, Simultaneous (SquareKit), Iteration,
CompiledCountdown, JointExecution, BranchExecution and ProducerSearch.
The two candidate authors also had Forms and its compiled module.

The check wrapper saved the current file before invoking
`lean -DwarningAsError=true LETTER.lean` in a private directory with
the frozen library on LEAN_PATH. Check times are UTC. Each earlier check
is a unified diff from the next check back to that input. Apply in
descending order starting with the submitted file. Environment activation
messages are omitted. Notes are author reports, separate from assessment.

## A

[Submitted file](A.lean)

| Check | UTC | Exit | Nonblank lines | SHA-256 |
|---|---|---|---|---|
| 1 | 21:53:57 | 1 | 82 | `0909d3d859bf6cadef6ebaa580ef94b10678f343caeeddb048d7b75c903d4d68` |
| 2 | 21:54:02 | 0 | 83 | `4f50c740608e0da96c7811188af1fd00abfeaf08e468c34485a630bcb69b1dcb` |

### A check 1

~~~~
--- A.lean
+++ A.lean
@@ -35,2 +35 @@
-    rw [ih, Nat.add_assoc]
-    rfl
+    rw [ih, Nat.add_assoc, total inc (k+1)]
~~~~

~~~~
A.lean:35:27: error: Invalid rewrite argument: Expected an equality or iff proof or definition name, but `total inc
  (k + 1)` is a value of type
  ℕ
~~~~

### A notes

~~~~
A passed on check 2 with no Lean warnings. Check 1 rejected a rewrite
because I supplied a recurrence value where Lean expected an equation or
definition name. Definitional equality after associativity closed the goal.

I wrote the permit and counter tests, the two increment functions, an
independent sum recurrence, and inductions on remaining and on fuel.
PartialLoop.adequate supplied the equivalence for every input and answer.
The disabled jump is a self-loop even at zero. Every finite run then
suspends, ruling out unconditional termination and any selected answer.

I lifted the decision tree structurally to carry the audit register and
increment it exactly on jumps. The local erasure proof was an induction
over that syntax with a case split on each classifier result. PartialLoop.cuts
and transport handled the rest for all schedules and initial audit values.
The increment change required no new general proofs. From (2,5) at rate 3,
the two runs deliver 11 and 14 after three ticks. Examples also exercise
suspension and the extra counter, including disabled calls at zero.

I used the supplied sources, especially PartialLoop, CompiledCountdown and
JointExecution, and ./check. No external help or supply failures.
~~~~

## B

[Submitted file](B.lean)

| Check | UTC | Exit | Nonblank lines | SHA-256 |
|---|---|---|---|---|
| 1 | 21:53:55 | 0 | 65 | `4c223856b584e4a023880222e5581febc85a519c520456b7d898d0621d018898` |

### B notes

~~~~
# B · Metered traversal

The first ./check passed without Lean diagnostics. No probes, retries,
supply failures or outside assistance. I used Forms.lean and supplied
sources including PartialLoop, CompiledCountdown and JointExecution.
No compiler messages cost work.

I supplied the three executable fields for the meter, an independent
surcharge recurrence, induction on remaining with charge generalized,
and induction on budget for disabled execution. The delivery equivalence
specializes adequate in reverse. The false permit forces an unchanged
back edge even at zero. Every finite budget therefore leaves a residual
and adequacy excludes every answer in the selected solution. Totality of
each body field cannot imply termination of this loop.

The audited representation delegates all three fields to the same meter
on the projected input and increments the audit register on each jump.
Loop.move handled cuts and transport. I supplied three reflexive proofs
for the test, output and next state under projection. The field arrangement
made the equalities definitional. The conditional hypotheses were unused.

Changing the increment required only a different function argument and
new checks. For two remaining, charge five and rate three the answers are
11 and 14. Both programs suspend at zero after cuts [1,1] before returning.
I checked selected membership, disabled suspension and erased execution
for both, plus a disabled audited run at zero. No general proof changed.
~~~~

## C

[Submitted file](C.lean)

| Check | UTC | Exit | Nonblank lines | SHA-256 |
|---|---|---|---|---|
| 1 | 21:54:05 | 0 | 76 | `5de70966ce4bec50006bb9fe518d8b38b8e506ec9ee450b9804bf6d408be2bca` |

### C notes

~~~~
C passed on check 1 with no diagnostics or outside assistance. I used the supplied baseline modules, the brief, ordinary Lean reasoning and ./check. No diagnostic messages cost work.

I supplied the pointwise causality proof for the delayed body and a zero-index counterexample for the undelayed update. Swapping registers changes the seed and both coordinate formulas. Keeping the summands in their original order after substitution makes the square for map_solution reduce by cases on the index. For execution I showed that iteration satisfies the guarded equation and used unique to connect advance_correct to solve. That proof serves both interpretations. At index three the first clock gives (14,21), then agreement gives (21,14).

I defined mirror and reversed and proved the fold equation by tree induction. The changed operation restores the original operand order locally at every fork, so no commutativity, associativity or ordering hypothesis is needed. I applied returns and dynamic_returns at their respective budgets on the actual mirrored tree. The asymmetric digit example gives 51 with mirroring alone and 123 with both changes on both machines.
~~~~

## D

[Submitted file](D.lean)

| Check | UTC | Exit | Nonblank lines | SHA-256 |
|---|---|---|---|---|
| 1 | 21:54:51 | 0 | 64 | `085b6fe75adf92208bf5a5d99988c46da2a662baf0b55fe06b87b62f52cda6a4` |

### D notes

~~~~
The first check passed without Lean diagnostics. No assistance or supply failures.
I supplied both seeds and coordinate updates, proved commutation at zero and
successors, and applied map_solution pointwise. The constant streams (0,0)
and (0,1) already disagree after the undelayed update at time zero. To check
the calculation (2,5) → (6,7) → (8,13) → (14,21), I used advance_correct
and the delivery equality to compute the solution, then swapped the result.

Clock supplied the cons equation and guardedness, and atTick removed the
proof connecting each run to solve. I still had to relate the two clocks.
I supplied mirror and reversed, then proved the value equality by induction.
Each fork changes child order twice, so op receives the same arguments in
the same order without any law. foldBoth paired the two execution proofs
and let one rewrite transport both. I checked the mirrored digit tree at
budgets 6 and 8, obtaining 123 with reversal and 51 for the plain mirror.
These conveniences are supplied Lean definitions and theorems.

One check, 64 nonblank Lean lines. All obligations discharged.
~~~~
