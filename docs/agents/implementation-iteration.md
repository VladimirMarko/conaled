# Iteration recovery

Use this when implementation repeats work without resolving an obligation,
experiments duplicate substantial setup, or an interruption leaves validation
uncertain. Routine edits do not need a separate plan or inventory. Keep the
recovery in the existing task and review record.

## Recover a usable checkpoint

1. Map the remaining acceptance conditions to checked components, unfinished
   constructions and blockers. Distinguish a helper passing from the requested
   end-to-end result. Preserve the original contract and useful failed cases.
2. Identify the current source, dependency and toolchain inputs, completed
   checks and surviving processes. Reuse matching evidence; an incomplete log
   or missing exit status is an interrupted check, not a pass. Preserve useful
   work before editing or restarting. A host interruption need not wait for a
   theorem or feature to be finished before this recovery can begin.
3. Identify what repeated attempts are failing to resolve. Separate a missing
   argument or capability from interface friction, elaboration, compilation,
   validation or orchestration costs. State which explanation the evidence
   supports and what remains unknown. Search existing public and internal
   facilities before constructing another workaround. For Lean failures, use
   the [formal-development guidance](formal-development.md).
4. Choose the next check by its consequence: discharge a required obligation,
   distinguish competing explanations, or reject an approach. State its inputs,
   expected evidence and what each outcome changes. After another failure on
   the same obligation, explain what the next attempt changes or reconsider
   the approach; repetition alone is not evidence of impossibility.

The recovery ends with preserved evidence, a current obligation map and a
runnable next check. Resume the assigned work then. Record unresolved process
improvements under an existing owner or a scoped follow-up rather than turning
recovery into a new architecture project.

## Reuse work while keeping checks meaningful

Extract stable shared setup into importable modules or fixtures instead of
copying it into each experiment. Use an isolated development location for
unaccepted material. Check a changed prerequisite before launching consumers
whose results depend on it. Independent checks may still run in parallel.
Reuse successful outputs only when their source, transitive dependencies,
configuration and toolchain match; rebuild affected consumers after changes.
Use the project's existing incremental build support where it fits.

Keep logs, exit status and input identity with the check. Report measured costs
separately from estimates; fewer duplicated source lines do not establish a
speedup or token saving. A private development check does not replace the
[candidate validation and independent reviews](review-loop.md).

Consider integrating a coherent portion once it has a useful interface,
checked consumers and its own reviewable contract. Apply the ordinary review
and publication requirements, and leave the enclosing issue open until all its
acceptance conditions are met. Stable experiments are candidates for reuse,
not automatically suitable public library interfaces.

## Waiting and delegation

When agent tokens are the bottleneck, reduce repeated supervision before
optimizing compiler time. Prefer completion notifications or blocking waits
within the host's responsiveness limits. If polling is necessary, choose an
interval suited to the expected duration and lengthen it after unchanged
results. Inspect logs when a result, failure, exceeded expected duration or
other concrete anomaly calls for a decision. Avoid alternating status polls,
log tails and process listings that answer the same question.

Give a delegate the outcome, owned scope, stable inputs, required evidence and
conditions for reporting a blocker. Let it complete that assignment; intervene
for a reported blocker, changed requirements, conflicting ownership or a
concrete sign of stalled work. Do independent work or wait rather than
repeatedly requesting status, rereading its evolving files or duplicating its
investigation. Reuse the existing worker and review loop for corrections.
This does not remove the required independent review axes.

Keep user updates responsive under the host's communication requirements.
An update can report that a known check is still pending without another
inspection. Report meaningful results and decisions; avoid launching extra
investigation merely to produce a progress message.

Assess orchestration changes with the [workflow audit method](workflow-audits.md)
and its existing [#192 follow-up](https://github.com/VladimirMarko/conaled/issues/192).
Distinguish worker, coordinator and tool-wait costs where measurements permit.
Count unchanged polls and repeated reads separately from useful interventions;
report unavailable token attribution. A shorter build or fewer agents alone
does not establish lower token cost. Use bounded comparisons while retaining
validation coverage and review independence.
