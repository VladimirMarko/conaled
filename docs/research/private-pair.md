# Two private jobs on one journal

Two jobs suffice to reconstruct all reservations if the scheduler
has exclusive authority. Restoring a journal then tests at most
three candidate names. But even with the selected disk and both
owners in hand, recovery still needs to distinguish an installation
in progress from a published reply.

## Protocol

Keep a shared selected name and disk, and two fixed job registers
with the [private slot](private-slot.md) format. Only the scheduler
can create a reservation or return a reply. It serializes commands.
A command addresses the first or the second register. The
[implementation](../../Applications/Durability/NarrowPair.lean)
uses swap to view the chosen register first, sharing the same
disk. This is a choice of perspective with no persistent reorder.

* To admit a job require its register idle, the other register
  outside intent, the selected name free and capture successful.
  Even a ready reply in the other register holds its owner until
  retirement. A failed attempt leaves the state unchanged.
* Rollback can pick the first name held by neither job whenever
  both jobs are outside intent. It can reuse the current selected
  name if free. Restore stalls exactly when all names are
  held or an intent is outstanding. The phase check applies even
  if a third name is free.
* With no other intent the scheduler can cancel a pending job
  to make a refusal ready, or decide it to store a reply and
  target disk in an intent. Until restart completes that intent,
  attempts to change the other job have no effect. An install
  can write the target disk before restart. The intent still
  hides the new reply. Poll reads the addressed job and returns
  a value just for the ready phase.
* Restart of the intent job installs the target and makes the
  reply ready. Polling can repeat. Only a clear directed at
  that ready register with the other outside intent retires
  it. No client can use an old job handle after reuse. This
  model has no such handles.

## Why a decision survives interference

The safety invariant keeps the owners distinct and allows at most
one intent. A pending ticket records its own owner. While that
owner is selected, the ticket is exactly what current capture
returns. For an intent whose owner differs from the current
selection, its target equals the selected disk.

The last condition protects the other pending ticket during
installation. An intent on a different name from the selector
cannot modify the disk. If installation can change it, the
intent owns the selection, so the other ticket cannot own it.
A restore always moves to a free name. These facts give
`Safe.history` including failed calls and interrupts.
`Safe.decision` therefore needs just a pending job and the
absence of another intent at a safe prefix. With matching owner
it installs the captured frame at the successor revision.
Otherwise it reports stale and leaves the disk intact.
With two pending jobs at most one matches. Either decision may
go first. Without intervening rollback or cancellation, deciding
and restarting one preserves the selection and the other pending
job, so the same test still applies to the second.

`Safe.frozen` covers every sequence without the focused intent's
restart, including repeated installs and a second publication
attempt. Completing the intent afterwards gives the same whole
state as immediately completing it. The swap law gives the same
guarantees in the other direction. By `receipt` a ready reply
persists until at least its own clear attempt. By `Safe.release`
clearing it outside another intent releases a name and makes
restore possible.

## Crash boundary and costs

Use three independently atomic durable registers. Write a pending
job, then its intent, then the selected name and target disk,
then the ready job. Persist each before its successor. Restart
in the model combines the last two actions. A crash between them
is exactly the state reached with install alone. An interrupted
retry can repeat that install. A crash before any individual
atomic write takes effect leaves the previous prefix. A clear
adds one register write. A rollback changes the selector and
disk together in one write. Cancellation changes one job.
No acknowledgment of readiness may precede durable ready state.

This argument assumes coherent reads by one scheduler, no torn
writes, no hidden holds, no restoration of job registers from an
older archive and no untracked effects outside these registers.
It gives neither delivery exactly once to external clients nor
liveness when restart or retirement is withheld.

With n positive names and b = ⌈log₂ n⌉, use b bits for the selected
name and four for two phase tags, in addition to the disk and
the sum of the [two job payloads](private-drafts.md#space-and-logical-charges).
That encoding assumes recoverable initial and restored disks.
At 50,000 names this is 20 common bits outside the disk before
payloads. No n-bit map is stored. Neither a separate lock bit
nor a third phase record is required. Unbounded revisions still
need variable space. Poll checks one register. Restore inspects
two phases and evaluates at most six owner comparisons. It
constructs at most three candidates. The fourth name cannot be
needed because at most two names are held. The pool projection
used for comparison does construct the bitmap. It is outside
the update path.

## Checked histories

Build [the examples](../../Examples/PairCases.lean) with
`direnv exec . lake build Examples.PairCases`.

With two names, capture at zero, roll back to identical bytes
at one and capture there. Both names are held. Decide the second
and install. A publication attempt on the first has no effect.
Neither reply is visible. After restarting the second, its
reply says switched. The selected disk and both owners are
identical across the restart, yet the same first decision now
proceeds. Its restart reports stale. Clearing the first allows
rollback to zero without disturbing the second receipt.

With three names, complete the first job on zero. Admission
on the other register fails because zero remains held. Roll
back to one, complete a new job there and roll back again.
The selector moves to two and both successes remain visible.
They record earlier publications. Neither asserts that its
frame is still selected. A 50,000-name example also returns
two with zero and one held.
