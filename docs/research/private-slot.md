# Derive availability from the private job

A [single private service](private-drafts.md) admits at most one
draft. Keeping the occupied name in the current job already records
the entire reservation set. This lets us drop the bitmap without
changing a single restore choice, including the first available name.

## Recover the lost field

[Erase](../../Applications/Durability/NarrowSlot.lean) the held vector,
retaining the selected name, disk and job. An idle job means all names
are free. Otherwise exactly its owner is held, including after the
decision, during installation and after a lost acknowledgment.
`Service.Safe.bits` proves that reading any old bit equals comparing
the job's optional owner to that index. `Slot.faithful` recovers
equality of any two safe states from equality after erasure.

The executable operations never build that vector. Submission from
idle can try capture immediately. A failed capture still fails. During
installation refuse rollback. Otherwise choose zero unless the job
holds it. In that case use one if it exists, or refuse. `Slot.first`
matches this with the ordered list search, including the empty
index type for which no service state can be built. Both operations
agree on options, so even a successful restore that selects the
unchanged disk differs from refusal.

`Slot.step` commutes with erasure for every safe state and action.
`Slot.history` iterates this proof using preservation of safety. From
any retained safe prefix the submit, restore and polling equalities
therefore apply again, for any possible continuation. Interrupted
installation, cancellation and release use the original commands.
No crash proof needs access to the removed bits. In particular two
different safe snapshots cannot become equal through erasure.

## What it saves

At n positive names and b = ⌈log₂ n⌉ the common fields outside the
selected journal now cost b+2 bits. All job payloads, including the
duplicate owner in a pending job, have the [earlier sizes](private-drafts.md#space-and-logical-charges).
Each retained full version saves n logical bits. A shared bitmap
across versions may have cost less than n fresh bits per edit.
Unbounded revisions still need separate space.

The register write and barrier counts are unchanged. A normal
publication from idle through clear costs four job writes and one
selector write. The atomic job register is smaller because it need
only publish the job. The selector still stores the name and disk
together. Order and durability requirements remain. There is no
bitmap write to complete later.

With one name we save one bit. With 50,000 we save 50,000 bits.
The previous list of n candidates had to be formed before searching.
Under this invariant it already tested at most two bits, since at
most one name can be held. The new choice forms no list and tests
only whether zero is held, with the one-name boundary handled
separately. Capture and release no longer inspect or update a vector.
These are logical costs excluding register encoding, payload transfer
and allocation. They make no timing claim.

## The authority condition

The [two-producer control](../../Examples/SlotCases.lean) starts with
a job holding zero and a restored disk using one. If a second producer
now holds one behind the first job's back, both states have the same
erasure. Without that producer, restoring the same disk succeeds
on one. With it the pool is full and must refuse. No function of the
erased state can give both answers. The extra hold violates the
private service invariant. Even serialized access needs to retain
the other producer's ownership or drain it before this interface
can be used. A concurrent writer would also require synchronization
outside these transitions.

```sh
direnv exec . lake build Examples.SlotCases
printf 'import Examples.SlotCases\n#eval Durability.Narrow.Ownership.answers\n' | direnv exec . lake env lean --stdin
```

The eight true results check busy refusal, blocked restore, recovered
reply, ineligible capture, first free selection, erased equality,
full-pool refusal and the unsound success with an independent hold.
