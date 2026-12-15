# Narrowing a live journal to signed bytes

An empty journal can safely change format. A writer then commits 0
while the owner is preparing the empty replacement. Even though 0
fits in a byte, installing the checked copy loses that commitment.
The owner must still check which revision is authoritative.

The [experiment proposed in the evolution study](conditional-evolution.md#next-experiment-for-the-durability-programme)
separates three questions. Can the current records be encoded exactly?
Does the staged frame still describe the selected journal? What may
future callers submit? Each has a different answer.

## Eligible images

The service has one epoch, 0, and two keys, 0 and 1. Each key occurs
at most once. The old journal stores chronological integer records.
Its supported readings are −129, −128, 0, 127 and 128. A receipt
keeps the whole request. The new journal holds signed `Int8` readings
and uses the existing [newest-first codec](../../Applications/Durability/Upgrade.lean)
with a record count. The model tags the selected reader separately
from the shape of the body so a mismatch can be observed.

The [validator](../../Applications/Durability/Narrowing.lean) checks
old validity and exact equality after narrowing then widening the
entire list. For any integer, the cast round-trips precisely between
−128 and 127 inclusive. Thus `ready_iff` characterizes successful
preparation by the service invariant for the target phase. A wide
reading can be legal in the old journal while blocking conversion.
The reader rejects malformed lengths, mismatched tags, duplicate
keys, other epochs and unsupported data, including a framed byte 7.
A valid header alone cannot detect reordering or authenticate data.

The proof `ready_recovers` gives the exact original list, in order,
when the prepared frame is selected. Conversely, every successfully
recovered disk is the canonical encoding of a valid state. Only use
`encode` on valid states. Casting alone wraps 128 to −128 and −129
to 127. An occupied key compares against the original request before
any range test, including after the switch. Offering 128 against a
stored −128 is a conflict. Offering 128 at a free key in the new
phase is refused. Before the switch a fresh 128 can commit, and a
failed switch leaves it available for exact replay.

## Admission and the switch window

The [machine](../../Applications/Durability/NarrowSwitch.lean) recovers
before each command. A read returns the exact integer or absence.
An offer uses [serialized submission](../../Applications/Durability/Publication.lean).
Only a fresh legal request reaches the offer cuts. An interruption
before commit and a lost acknowledgment both report interruption.
Only the latter appends. A retry with the original request replays,
and a differing request conflicts. Neither changes the revision.

The input schedule selects a switch cut and optionally one racing
offer. The reply records the racing outcome separately, including
the difference between no race and an interrupted offer. The race
runs under the phase selected at the start, even if preparation
found an ineligible or already current image. Thus every supplied
offer gets its ordinary semantics. Use this precedence.

1. Recover the selected image. Reject unreadable input before any
   command. Capture its immutable contents, phase and revision.
   An eligible old capture determines a candidate frame.
2. Finish the racing offer, including any recovery. Already current
   returns `already` and an ineligible old capture returns refusal.
   Both retain the post-race state.
3. For an eligible draft, interruption during copying or after
   staging but before selection leaves the post-race disk in charge.
   These cuts are observationally identical. No partial private
   copy is recovered or charged.
4. Compare phase and revision as part of atomic selection. Mismatch
   reports stale, even if the schedule asked for a loss after selection.
   That point was never reached. Success selects the earlier frame
   and its reader together. The new state survives loss of the reply
   after selection. Completion reports success.

The revision is an unbounded natural number, incremented on every
fresh commitment and successful switch. It need not start at the
record count. For the modeled race, `race_spec` proves that equal
revisions are equivalent to equal chronological contents, and a
matching revision implies the original state. It uses the fact that
the only possible change is an append with a revision increment.
The integer reference compares lists. Installation compares only the
captured token and phase. The `install_spec` proof connects the two
along this execution. Importing an unrelated draft with the same
token breaks the argument, as the two-owner control shows.

The one-step result `runDisk_eq` composes to `resume` from any
recoverable disk. For arbitrary finite commands, including another
race at each switch, it gives the reference replies, exact recovered
state and every final keyed read. A repeated switch cannot discard
a subsequent admission. The [named controls](../../Examples/NarrowCases.lean)
also demonstrate a successful conversion, lost switch reply,
continued operation and both deliberately weakened protocols.

## Executable comparison

In the development shell run

```sh
lake build Examples.NarrowComparison
lake env lean --stdin <<'LEAN'
import Examples.NarrowComparison
#eval Durability.Narrow.Trial.sweep
LEAN
```

The [independent model](../../Examples/NarrowComparison.lean) keeps
two optional integer slots and an order bit. It tests membership in
the three convertible readings directly and detects interference by
a change in slot occupancy. It renders the expected physical frame
by cases on the slots and their order. It shares the request and
response vocabulary with the proof. Its transitions do not call the
journal operations, validator or conversion routines.

Compare replies, both keys, phase, revision, chronological records
and raw selected data. Two keyed reads cannot distinguish the two
orders of distinct keys. The comparison rejects reordered data
even with identical replies. It also rejects suppressing a commit
under the same reported interruption and stale result.

* Start with the empty history, ten singleton histories and fifty
  ordered pairs. Initial revisions equal their lengths in the sweep.
  A separate proof starts at revision 71.
* Each of 61 starts has 31 choices of race, including none, and
  four switch cuts. These give 7,564 first transitions. Of the
  completed attempts, 695 switch, 80 detect stale captures and
  1,116 refuse conversion. Without a race 25 switch and 36 refuse.
* The 86 reached states close under two reads, 30 offers and 124
  switch schedules. The sweep checks all 13,416 outgoing transitions.
  Full agreement at each edge lets the next edge start from the
  expected state. Every transition depends only on that state and
  its command. Thus these checks cover 7,564 traces with empty suffix,
  1,179,984 with one further command and 184,077,504 with two.
  The sweep reuses the checked transitions to count these traces.

The two smallest failures both start empty. Without revision checking,
one intervening commit suffices. The offer of key 0 and value 0 loses
its acknowledgment. The unchecked switch drops the row. A retry
publishes again instead of replaying. Without joint selection, changing
only the reader tag leaves an unreadable old body even with zero
records and no writer. This failure is distinct from successful
recovery with an absent key. The controls model shape mismatches.
Arbitrary physical corruption is outside the model.

## What the owner still needs

A stable immutable snapshot permits overlapping conversion with the
modeled offer. The owner must retain the capture through that writer's
recovery or cancel the draft. No unfinished old attempt or external
effect can straddle installation. Keep writers serialized at the
comparison and selection point. If writers can bypass the revision
or the platform cannot select atomically, quiesce them and use a
separately justified recovery protocol. The proof assumes a persistent
non-reused revision in one lineage, durable complete selected data
and reader, and recovery from that selection before further work.
It gives no physical crash test, progress guarantee or rollback
protocol after narrower admissions. [Physical feasibility](https://github.com/VladimirMarko/conaled/issues/581)
remains independent.

Finally, conversion cannot manufacture missing provenance. The
`no_origin` theorem uses two instruments producing the same admitted
reading 0 under the same epoch, key and revision. Erasing the instrument
gives the same eligible disk. A function of that disk and key cannot
return both required labels. An independent record or a permitted
unknown answer changes the contract.
