# Author checks and notes

The queue interface was hashed at Fri Dec 18 22:19:23 UTC 2026.
The brief joined the manifest at Fri Dec 18 22:19:47 UTC 2026. Verify [the hashes](Freeze.sha256)
with `sha256sum -c Freeze.sha256` in this directory. Each author received
Brief.md, QueueInput and its compiled module, the Lean toolchain file, a
check wrapper and sources for PartialLoop, SelectedFixedPoint, Symmetric.Core
and AbstractFIFO. Named also received the original Forms and its compiled
module, including its transitive imports. The library baseline is in
[the brief](Brief.md).

The check wrapper saved the current file before invoking
`lean -DwarningAsError=true ARM.lean` in a private directory with
the frozen library on LEAN_PATH. Check times are UTC. Each earlier check
is a unified diff from the next check back to that input. Apply in
descending order starting with the submitted file. Environment activation
messages are omitted. Notes are author reports, separate from assessment.

## Direct

[Submitted file](Direct.lean)

| Check | UTC | Exit | Nonblank lines | SHA-256 |
|---|---|---|---|---|
| 1 | 22:20:33 | 1 | 76 | `41596d4215e5ee26120fdbe9daef386b661589f67cf7b2ec7d32978d20418ded` |
| 2 | 22:20:42 | 1 | 84 | `e8f2ef790a5ec2c93406aee39d7ffa0b9d8e13532e598b7b4b468ffcd9f97edf` |
| 3 | 22:20:45 | 0 | 85 | `a8b48673312bc0a1680358ff0f23da6b6531a89020990e4e43775e9ee22f355a` |

### Direct check 2

~~~~
--- Direct.lean
+++ Direct.lean
@@ -68,2 +68 @@
-    rw [hr] at e <;> simp at e
-  exact congrArg Sum.inl e
+    rw [hr] at e <;> simpa using e
~~~~

~~~~
Direct.lean:68:21: error: `simp` already closes the goal

Hint: Use `simp` instead of `simpa`:
  [apply] simp at e

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`
~~~~

### Direct check 1

~~~~
--- Direct.lean
+++ Direct.lean
@@ -67,2 +67,2 @@
-  cases hr : run (packed special) [1,0,2,1].sum (.inr (start [2,5] 0)) <;>
-    rw [hr] at e <;> simpa using e
+  cases run (packed special) [1,0,2,1].sum (.inr (start [2,5] 0)) <;>
+    simp_all
@@ -84,9 +83,0 @@
-theorem no_delivery (n : Nat) (a : Int) :
-    run (packed (fun x => some x)) n (.inr (start [0] 0)) ≠ .inl a := by
-  have h := sessions (fun x => some x) [n] (start [0] 0)
-  simp only [List.foldl_cons, List.foldl_nil, decode_start, suspended,
-    List.sum_cons, List.sum_nil, Nat.add_zero] at h
-  intro e
-  rw [e] at h
-  contradiction
-
~~~~

~~~~
Direct.lean:62:75: error: unsolved goals
case inl
val✝ : ℤ
e : Sum.map id decode (run (packed special) 4 (Sum.inr (start [2, 5] 0))) = Sum.inl 10
⊢ val✝ = 10

case inr
val✝ : Packed
e : Sum.map id decode (run (packed special) 4 (Sum.inr (start [2, 5] 0))) = Sum.inl 10
⊢ False
~~~~

### Direct notes

~~~~
# Direct FIFO trial

The third ./check passed and I stopped there. Direct.lean has 85 nonblank
lines including examples, one documentation comment and module framing.
The supplied QueueInput.lean adds 25 shared nonblank lines. I used the
brief, supplied sources and ordinary Lean knowledge without outside help.

I used a total classifier per body, with identity return and jump branches.
The packed classifier sees only the credit, policy and peek, pop and push.
For arbitrary valid queues, the one-step square uses the view laws to split
empty, removal and removal with insertion. In the last case the inserted
value cancels between credit and pending sum. If it is omitted, the example
decodes the earned charge as -1 instead of 2. No positivity or termination
assumption is required. The unit of work is a complete classifier step.

I applied cuts and transport to get sessions for every list of budgets,
including empty lists and zero cuts. For answers I applied adequate on both
sides, transported at the same budget and split the packed result. Both
special examples use sessions and decode_start, reducing the reference
computation. The singleton reinsertion case uses tick induction, sessions
for packed finite non-delivery and answers for least-meaning nonmembership.

Check 1 left both cases of delivery open because simp_all did not relate
the split to the mapped equality. I retained the split equation and rewrote
the equality explicitly. Check 2 rejected unnecessary simpa in one branch.
Simplifying the hypothesis and lifting the answer equality solved this.
No outstanding items within the brief. Independent evaluation and integrated
audit belong to the enclosing trial.
~~~~

## Named

[Submitted file](Named.lean)

| Check | UTC | Exit | Nonblank lines | SHA-256 |
|---|---|---|---|---|
| 1 | 22:20:34 | 0 | 80 | `46bf8e0d732b4dbc810a4cff967e55f2f3d4db761d302c4064aad2f32c86e6f2` |

### Named notes

~~~~
# Named trial

The first complete submission passed ./check (exit 0, no Lean diagnostics).
One invocation, zero failures, no probes. I left the source unchanged.
I used the supplied material and ordinary Lean knowledge without outside
solutions or assistance. Independent evaluation remains with the evaluator.

## Statement review

Both bodies project executable Loop records. The reference removes the
head, earns its value and optionally appends. The machine uses peek for
the stop test and again for recurrence, pops and optionally pushes, adding
only the new value to credit. Both return the second field when empty.
The unreachable empty recurrence returns its input. One body is one
logical tick. No time bound or termination premise is used.

The main proof work was accounting for the pending sum. If the tail sums
to t and credit is c, earning x gives c - (x + t) + x. With insertion
this equals (c + y) - (t + y), otherwise c - t. The queue view lemmas
and omega discharge these cases. Loop.move handles cuts and transport,
leaving test agreement, output under the true guard and recurrence under
the false guard. Giving the recurrence a total definition and repeating
peek were costs of the record shape. No comparative ease claim follows.

sessions covers all policies, packed starts and lists of budgets, with
decoded residuals and unchanged answers. The singleton cut and adequate
give both directions of answer membership for the same budget witnesses.
decode_start covers all lists and initial charges. The checked examples
use the general theorem for the one-tick residual and delivery across
[1,0,2,1]. The omitted-credit machine keeps the same queue transition,
so its first projected charge is -1 instead of 2. The perpetual singleton
is proved suspended for every reference budget by induction, excluding
every packed answer through meanings and adequacy.

There are 80 nonblank lines in Named.lean including imports and examples.
Supplied preparation is separate, 25 nonblank lines in QueueInput.lean
and 52 in Forms.lean including unrelated forms. No incomplete items.
~~~~
