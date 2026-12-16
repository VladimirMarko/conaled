# When may a journal reuse a branch name?

A name can return to the pool when no operation can still present
a draft from its previous use. Readable snapshots alone need no
reservation. The distinction matters when a switch takes effect
but its caller loses the reply and tries again after a restore.

## A finite rule

Keep the [complete comparison](draft-ownership.md) and replace
its external increasing allocator by a [pool](../../Applications/Durability/NarrowPool.lean).
Take n positive and a single selected branch. Store its name
between zero and n−1 and a reservation bit for each possible name.
Use one shared reservation table for every selector operation.

* Only the current selection may issue a draft. Check that its bit
  is free and the old journal is eligible. Reserve before releasing
  the draft. A second request while busy returns no ticket.
* A holder can present an intact copy for comparison and atomic
  installation any number of times, including after lost replies.
  Keep the reservation across successful publication as well as
  failure. Use ordinary journal commands for same-branch evolution.
* Reading an archive never authorizes publication, new capture or
  reinstating its old reservation table. Selecting a fork or
  restoring a valid snapshot scans the current bits and takes the
  first free name. Even the currently selected name is eligible if
  free. Failure returns `none` and leaves the selector unchanged.
* An external retirement operation closes issuance to the holder,
  drains or revokes every possible presentation including delayed
  messages and retries, then clears its reservation. Serialize this
  release with admission. The operation itself must be fenced.
  A delayed duplicate release after reuse would clear someone
  else's reservation.

A capture and any delayed copies count as one holding. This design
admits one outstanding capture per name. A single presenter inside
a trusted service can implement retirement by joining its worker,
closing the channel and clearing any durable pending work before
releasing the slot. If another machine can retain a copy indefinitely,
that join provides no such guarantee. Wait, keep the reservation,
or require a separate authority to invalidate that machine's channel.
A timeout or a lost acknowledgment by itself gives no proof.

## What survives a restore

`Live` describes the interval in which a particular reservation
cannot be retired. It allows arbitrary disk updates on the same
selection, other holds and releases, and any number of successful
restores using the allocator. Failed operations need no transition.
`protected_owner` keeps the bit set throughout. Once the selection
differs from that name, it cannot return while the interval lasts.
A successful restore must choose a free name. Thus `fenced` makes
both old comparisons return stale at every subsequent cut within
the interval, regardless of disk contents.

Use full comparison for actual presentation. `after_hold` gives
the reference outcome, recovery, all subsequent retry and command
replies and final keyed reads from a recoverable current disk.
It delegates exact comparison to the original journal proof.
A matching owner alone gives no permission to install. The more
permissive disk-update relation in the fencing proof would not
justify a short revision comparison on the same branch.

## Space and progress

The additional persistent state is n bits and a selected name
requiring ⌈log₂ n⌉ bits. A ticket carries that name alongside the
unchanged revision and frame. These are logical field sizes.
Holding adds a bit test and, on success, one durable bit change.
Retirement adds a clear after the external drain. Restoration
materializes n indices with `finRange`, tests at most n bits,
and on success publishes a name and disk together. Physical
copies of vectors, encoding, synchronization and the time or
storage needed to drain messages are outside these counts.
The drain can wait forever. A crash may strand a reservation,
including when capture succeeded but its response was lost.
The table and serialized selection must survive journal rollback.
The proofs assume atomic transitions and that no process can
forge a retirement or bypass the allocator.

`blocked` gives the exact refusal condition. All bits must be in
use. Releasing any one then permits a restore, and `only_free`
forces that very name if the rest are held. Progress therefore
requires a spare or a completed drain and a chance to select before
another reservation takes the spare. An inactive reader with an
unrevoked capability can prevent progress in a full pool.

## Why an indefinitely delayed draft changes the result

Ask for n+1 captures at successive incarnations of the same eligible
disk. With n names some two captures give identical tickets. At
the later incarnation any deterministic comparison receives the
same bytes from a new presentation and a delayed copy. Even a
comparison that knows the whole current history must decide the
same way on both. `exhausted` formalizes this by allowing a
different decision function at every incarnation. Accepting each
fresh draft and rejecting every older one forces an injection of
n+1 names into n. This argument assumes no extra distinguishing
data on presentation. A new authenticated channel or generation
number changes that input and carries its own freshness obligation.

## Two names

[Checked examples](../../Examples/PoolCases.lean) hold both names
and observe exhaustion. In another history, switching under name
zero loses its acknowledgment. The selected disk reports the switch
already complete, replays the offer and reads zero. Restoring the
old contents selects one. A delayed presentation from zero is stale.
The archived switched disk still answers its read. After retirement,
zero is free and restoring the original contents can select it again.
Intentionally submitting the old bytes after that point violates the
drain condition and passes even the full comparison.

```sh
direnv exec . lake build Examples.PoolCases
printf 'import Examples.PoolCases\n#eval Durability.Narrow.Ownership.outcomes\n' | direnv exec . lake env lean --stdin
```

The reply `[true, true, true, false, true]` checks a second capture's
refusal, exhaustion, progress after retirement, rejection under the
other name and acceptance after unsafe reuse.
