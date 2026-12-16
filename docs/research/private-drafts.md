# Drain a draft without an external retirement message

The [owner pool](reserved-owners.md) protects an old name while
a draft can return. Its retirement operation assumed that every
copy and delayed release was gone. A service can discharge that
obligation by keeping the only draft in a private slot. This limits
the whole service to one outstanding job, even with many names.

## Authority

Use one serialized process. A local scheduler decides whether to
capture, cancel, publish, poll, consume a reply or restore a valid
archive. A capture request refers to the current selection and the
only possible job. It returns success or refusal, never a draft.
The external world cannot present a ticket, queue a release or
retry a command by name. No tokens identify historical sessions.

After a process crash all local continuations are gone. The new
process starts alone from durable state. It polls or resumes the
current job. A lost acknowledgment is handled by polling that slot
again before clearing. The only consumer is local. Clearing means
that it has consumed the reply or elected to discard it. A later
poll cannot demand that reply. There is no exactly-once external
delivery or durable transaction over consumer side effects.

## Two durable registers

[Service](../../Applications/Durability/NarrowService.lean) uses a
selector holding owner and journal, and a control register holding
the pool bits and job. Each register replacement is atomic and
durable before the next starts. Physically the registers can be
pointers to complete immutable records. Their targets must be
durable before publication, retained until unreachable and valid
on restart. No primitive simultaneously changes both registers.
Assume no torn selector, untrusted restart state, concurrent
publisher or restored control register from an old snapshot.

1. Start idle with all bits clear. Submit takes a genuine hold on
   the selected owner, recording its ticket and reservation in one
   control write. A busy or ineligible submission returns none.
2. While pending, cancellation may replace the ticket with a
   refusal receipt. Otherwise decide by full comparison against
   the current root. Record the answer and target of successful
   completion as an intent in one control write. A stale decision
   records the unchanged disk. This write fixes the decision.
3. While the intent is present, block access to the journal,
   including rollback, until recovery. Install the recorded target
   on the same owner. After that selector write is durable, replace
   the intent by a ready receipt in one control write. The model
   permits interruption before the first write or between writes.
   `install` represents the latter cut. `restart` does both in order,
   repeating the selector write if needed.
4. Read the receipt without changing it. Only a ready receipt can
   be cleared. Clear its reservation and set idle in one control
   write. After an interrupted clear the service has the receipt
   or is already idle. It never schedules a delayed clear.

In idle, pending or ready state, restoring an archive selects the
first free name and the restored disk together. This is a selector
write. Rollback does not reinstall a job. A ready receipt describes
the earlier decision even if a restore intervenes before polling.
A failed operation leaves the registers unchanged. The action fold
uses these unchanged states for refusals. The service primitives
expose the actual options for submission and restoration. A poll
reads `poll` and leaves the state unchanged.

## Proof boundary

`Safe.history` maintains one reservation for the occupied slot or
none when idle. Every pending ticket has a genuine capture and a
live interval leading to its current selection. `restore_rejects`
uses the pool's fencing proof on a successful pending restore.
`retry` applies the original publication law for a pending job on a
recoverable current journal. The proof covers two intervals.
Before the first completed restart an arbitrary sequence can
include interrupted installs and attempted rollbacks. After that
restart, `receipt` preserves the recorded reply through any sequence
without a clear, including a successful rollback. Command replies
and keyed reads agree for every journal command list starting at
the recovered disk immediately after that first restart. Later
rollbacks may change this disk while preserving the reply.

`redo` proves idempotence. `frozen` handles every finite sequence
of attempted actions under an intent before completing recovery,
including installing the target repeatedly. The eventual restart
is identical to immediate completion. This proves the intermediate
cut is harmless under the register assumptions. The slot replaces
a draft by its decision before any installation. `inactive` shows
that once clear, no action sequence without a fresh hold resurrects
a job. Safety of arbitrary fabricated receipts is outside these
claims.

`progress` requires an uninterrupted opportunity to cancel pending
work, complete any already recorded intent, consume or discard
the answer and clear. A restore can then allocate. With one name
and a pending job, every finite number of restore attempts can fail
and leave the service exactly as it started. A consumer that never
accepts a receipt can keep the reservation forever.

## Space and logical charges

Let b = ⌈log₂ n⌉ for n positive names. Write R(v) for the bit
length of a self-delimiting encoding of revision v. Excluding the
selected journal, use n+b+2 common bits for reservations, selector
and phase. For a service starting idle on a recoverable journal
and restoring only recoverable archives, one possible inline
encoding adds the following bits.

| Job | Additional bits | Stored fields |
| --- | --- | --- |
| Idle | 0 | None |
| Pending | 2b + R(ticket.rev) + 20 | Reserved owner, ticket owner, revision and frame |
| Intent | b + 2 + R(target.rev) + 23 | Reserved owner, reply and target disk |
| Ready | b + 2 | Reserved owner and reply |

The [journal laws](../../Applications/Durability/Narrowing.lean)
give the bounds. By `at_most_two` and `ready_iff`, a captured
frame has at most two records. Session is always zero. Keep two
length bits and two slots in frame order, each with a key bit and
eight signed reading bits. Use padding for unused slots. A stale
intent keeps the current disk and a successful switch installs
the captured frame. By `canonical`, a recoverable disk can be
reconstructed from its revision, one phase bit, two length bits
and two ordered slots with one key bit and nine signed reading
bits each. This covers the five supported readings from −129 to
128, including the two that cannot be narrowed. Replies here
are refusal, stale or switched. The counts retain both owner
fields in a pending job even though they agree.

These are logical encoding sizes. Unbounded revisions preclude
a uniform finite bit budget. A pointer representation must also
account for its addresses and live targets. The counts do not
apply to fabricated jobs or unrestricted disk values.

From idle through publication and clear there are four control
writes and one selector write with five durability boundaries.
Cancellation and clear after capture cost three control writes
including capture. Each interrupted install that reaches the selector
can add one selector write and barrier. Restart from a durable
receipt and polling add no writes. A restore scans up to n bits
after forming n indices as in the pool and adds one selector write
and barrier on success. These are register charges. Capture,
full comparison, encoding, writing target bytes and any associated
flushes or reclamation are additional. A real service needs a
durable atomic update of job and reservation together, or a separate
proof of how to realize it.

## Controls

[ServiceCases](../../Examples/ServiceCases.lean) checks one and two
names. The single-slot service rejects another submission and stalls
on rollback. Recovering after the selector write matches an
uninterrupted switch. A repeated poll sees the same result. A
consumed receipt stays cleared over restart. With two names the
pending restore succeeds and the old ticket reports stale.
Finally a deliberate external copy survives release and passes
full comparison after identical rollback. Allowing such copies
would invalidate the protocol.

```sh
direnv exec . lake build Examples.ServiceCases
printf 'import Examples.ServiceCases\n#eval Durability.Narrow.Ownership.control\n' | direnv exec . lake env lean --stdin
```

The seven booleans check busy refusal, stalled rollback, redo,
receipt, reuse after clear, stale delivery and unsafe external
acceptance. All are true.
