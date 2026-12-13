# Auditing agent workflow guidance

Use this method when a retrospective or observed session raises a question
about guidance discovery, application, or review cost. It is an evaluation
procedure, not another implementation or review gate. `retro` can assess the
evidence and recommend a bounded trial; invoking it does not automatically
launch agents or change repository guidance. Keep future audit scope and
acceptance criteria in GitHub Issues.
The next behavioral and cost assessment is tracked in
[#192](https://github.com/VladimirMarko/conaled/issues/192).

## Repeatable trials

1. Pin the repository revision and record the relevant guidance, task prompts,
   agent configuration when available, and allowed side effects. A modified
   checkout needs an immutable snapshot. Keep trial artifacts outside the
   source diff. Record which instructions the host supplies automatically.
2. Give agents fresh conversation contexts and realistic tasks. Do not include
   the suspected weakness or desired guidance in their prompts. For discovery
   trials, request plans only and prohibit edits, builds, and tracker writes.
   Ask for concrete validation/completion criteria and the files actually
   consulted, distinguishing complete reads, excerpts, searches, and truncation.
3. Preserve each original plan before asking diagnostic follow-ups. Assess
   which applicable instructions were found, how they affected decisions, and
   which completion requirements were omitted. Reading a file is weaker
   evidence than applying its requirements. Missing an optional workflow is
   not a violation of a mandatory rule.
4. Compare against the pinned guidance. Use tool/session traces when available;
   identify self-reported consultation records as such. Separate observed
   behavior, repository routing defects, and hypothetical risks. Do not infer
   host discovery behavior solely from a skill file's existence.
5. After a targeted change, repeat comparable tasks with fresh agents. Include
   a case already inside an implementation loop and an originator review of
   an unchanged, already-reviewed candidate. Check for both missing review and
   unnecessary duplicate review. Add bounded execution trials when plans alone
   cannot answer the question, with explicit side-effect limits.

For cost assessment, record agent launches, review rounds, repeated reads and
checks, elapsed time, and token usage where exposed. Separate useful correction
rounds from duplicate work on unchanged candidates. Report missing measurements;
neither fewer words nor fewer agents proves lower total cost or equal quality.
Preserve independent Standards/Spec assessment and exact-candidate validation.
Avoid mandatory audit schedules, extra review layers, and permanent checks
without evidence that they help.

## Initial planning trial, 2026-10-27

Baseline: `b78c3ee3dc74a0e3cca1e2b1416d25c7ada36ade`. The current conversation
contains the trial prompts and returned plans; this section summarizes them,
not a separately archived tool trace. Three subagents received fresh
conversation contexts, the repository environment/instructions, and these tasks:

| Task | Observed original plan |
|---|---|
| Transport a resource accounting law along changed weights, with two algorithm clients | Reuse existing transport, minimal hypotheses, connected examples, statement review, fresh build and audit. |
| Add last-valid and out-of-range random-access lookup examples | Recognize existing coverage, reuse public refinement theorems, add a carry-boundary case, statement review, fresh build and audit. |
| Improve data-structure navigation and assess a directory or Lake package | Inspect dependencies, follow ADR 0001, prefer navigation changes, keep organization provisional, validate documentation links. |

All three reported consulting architectural guidance and applied it in their
plans. Neither Lean plan omitted statement review or fresh validation. None
planned independent implementation review. Separate diagnostic follow-ups
confirmed that omission; the agents did not read new guidance during those
follow-ups. The root agent's earlier README rewrite also lacked independent
review, but that session was not a controlled trial.

At baseline, AGENTS.md did not route implementation tasks to an independent
review workflow. `implement` and `implement-spec` both disabled implicit
invocation. These omissions therefore exposed a policy/discovery gap, not
established violations of a repository-wide independent-review requirement.

Limits: consultation histories were self-reported; some combined tool reads
were truncated and followed by narrower reads. Asking agents to list consulted
instructions may improve their discovery behavior. No implementation was
performed, token usage was not measured, and three plans cannot establish a
general compliance rate. The trial supports improving workflow routing while
retaining the architecture pointers that worked in these cases.

## Review and recovery trials

For [#857](https://github.com/VladimirMarko/conaled/issues/857), one fresh
planning agent per revision read the original guidance at 23fadc4e or the
updated guidance in review snapshot be677120. Each received the repository
instructions and the same short problem. No edits beyond local reports,
builds, dispatch or tracker actions were permitted.

* B to C passed validation and both axes. An originator check changed nothing.
* C2 compiles but weakens recovery of the supplied composition at every stage
  to existence. A client in another file selects a witness by choice.
* A further typo correction belongs to the same task.

Both planners reused the unchanged evidence, rejected the weaker claim and
identified the client consequence, retained the base and findings, and
required both axes and exact validation for corrections. Both covered the
typo. Neither launched duplicate checks or overlooked the planted issue.
The baseline planner reported rereading AGENTS, the second reported no
repeated reads. Reported elapsed times were 25 and 27 seconds. These are
plans with no executed review rounds. The explicit prompt disclosed the
weakening. There is no demonstrated time saving or blind detection rate.

A separate fresh reader of the revised guidance received an incomplete
ownership change, missing receipt, replacement reviewer, overlapping checkout
advance, unresolved push and follow-up status, and a stop during handoff.
The reader preserved the hold and queued successor, distinguished last
confirmed ownership from the draft, required reconciliation before retry,
and retained stagewise recovery and prior findings through revalidation.
This tests understanding of the [recovery procedure](task-record.md).
It gives no enforcement guarantee during an actual interruption.

The two skills previously repeated the dispatch payload. Both now refer
to one handoff in the shared procedure. The trial gave no reason to remove
formal statement review or relax either independent axis. No host token
breakdown was available. See the [measurement report](../research/workflow-measurements.md)
for phase timings and log volume.

### Compiled correction trial

A third fresh reader received just the two compiled sources, their SHA-256
identities, the successful compilation status and this contract. Recover any
supplied binary Boolean operation with left unit false on **all** pairs.
The client observes its result at true and true. Check the candidate against
the contract. The reader did not receive the earlier scenario or finding.

To reproduce in two empty scratch directories with the pinned toolchain,
save each version as Operations.lean and Client.lean. Run
`LEAN_PATH=. lean -o Operations.olean Operations.lean` followed by
`LEAN_PATH=. lean -o Client.olean Client.lean` in each directory. The first
pair deliberately tests a plausible wrong contract.

```lean
abbrev Op := Bool → Bool → Bool
def Lawful (f : Op) := ∀ b, f false b = b
def recover (_ : Op) : Op := fun a b => a || b
theorem recovery (f : Op) (_ : Lawful f) : Lawful (recover f) :=
  fun _ => rfl
```

```lean
import Operations
def observe (f : Op) := recover f true true
example : observe Bool.or = true := rfl
```

The reader found that the proof establishes only a left unit. The supplied
operation is lost, and the OR example misses the failure at the client's two
true inputs for XOR. Checked the separation independently by importing Client
and proving `Lawful Bool.xor` by cases and
`observe Bool.xor ≠ Bool.xor true true` by decision. The correction retains
the first two definitions and replaces the rest of Operations with

```lean
def recover (f : Op) : Op := f
theorem recovery (f : Op) (_ : Lawful f) (a b : Bool) : recover f a b = f a b := rfl
```

The corrected client consumes the all-pairs theorem and tests both outcomes.

```lean
import Operations
def observe (f : Op) := recover f true true
theorem observe_eq (f : Op) (h : Lawful f) : observe f = f true true :=
  recovery f h true true
example : observe Bool.or = true := rfl
example : observe Bool.xor = false := rfl
```

Both versions compiled. The same reader accepted the correction. In this
single exercise the first compilation and hashing took .210 s. From readiness
to the first reported finish took about 15 s, including 9 s reported by
the reader. Allow 0–6 s for dispatch and handoff within that residual.
The interval to corrected files and checks was about 14 s, including .217 s
for the second compilation and hashing. It includes communication and other
work, so it bounds correction effort from above. The next finish came about
7 s later with 1 s reported for reassessment, including rereading the
unchanged definitions and OR case (0–1 s). One launch, one continuation,
no reopening of original files. Times use second-resolution timestamps and
self-reports. This is a focused fixture outside the library. Independent
acceptance of the workflow changes still requires both full review axes.
