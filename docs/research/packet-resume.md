# What survives a pause inside a packet?

A caller submits a finite batch of letters to the [installed packet
transition](packet-compilation.md), then resumes the command service.
A second caller can interrupt between fetching a letter and applying it.
A third can correct or delete that pending letter. Which state can they
share? [#1480](https://github.com/VladimirMarko/conaled/issues/1480) separates
three observations that give different answers.

| Demand | Sufficient state | What forces the distinction |
|---|---|---|
| Requests after the batch | Final phase and supplied closed bit | Live continuations distinguish all four phases by [future tests](packet-quotient.md). |
| Next physical tick | Pending list, phase before it and whether its head is loaded | `missed_tick` separates two reachable states with identical logical cursors. |
| Repair at the cut | Phase of the unchanged prefix, pending letters and known edit position | `cannot_delete` separates two equal final phases. `reusable` characterizes prefix equality for arbitrary tails and all future live requests. |

Keep the ordinary compiled transition when a letter is atomic for the
caller. Use the split machine for observable loading. Keep the functional
decoder for that schedule. Add a relation only to compare different
amounts of work already credited.

## Calculate an observation before choosing a schedule

In [DeferredFold](../../Applications/Progress/DeferredFold.lean) the author
gives an action on a state and a letter. A logical step takes the head
and applies it. End returns the current state. Thus an invariant reporting
the final state must satisfy

~~~text
F([],s)    = s
F(x::xs,s) = F(xs,step s x).
~~~

Induction on the pending list forces `finish`, the left fold (`unique`).
`normal` checks the converse. This calculates a total observation for this
body. It does not reconstruct hidden state from an arbitrary final answer.

Start with the [queue](../../Examples/QueueCalculation.lean). Require a
decoder to preserve the pending signed list. Under no insertions, observing
the stored credit c at delivery forces

~~~text
balance(xs,c) + sum(xs) = c
balance(xs,c)           = c - sum(xs).
~~~

Associativity proves the first expression for the fold. Subtraction
solves the equation in both directions (`forced`). The resulting decoder
passes the stronger local check for **every** reinsertion policy by
[queue conservation](../../Examples/InterruptibleFIFO.lean) (`only_decoder`).
Testing the no-insertion restriction determined the candidate. Conservation
under insertion still required proof. A policy that requeues zero forever
has bounded refinement and no selected answer (`requeue`).

Transfer to [packets](../../Examples/PacketResume.lean). The action now
runs generated branches. Their existing square gives
`update (phase w) x = phase (w ++ [x])`. The same equations force the
completion observation at the cut to be `phase (w ++ xs)` by concatenation
(`letter`, `combine`, `forced`). No inverse of the transition is needed.
The step theorem applies on phases reached from words. Arbitrary natural
numbers in the machine need a separate reachability argument to claim
parser correctness.

## What the clock can tell us

The split body actually defers the installed update. Loading leaves the
logical cursor unchanged, spending one unit of potential. Applying consumes
one letter and restores the unit. `split_ok` checks these cases and return
at rate two. For n letters from ready, direct recursion needs n+1 ticks
including return. Splitting uses 2n+1 by counting those cases. The transported
deadline is 2n+3, allowing two extra ticks. From a loaded state the deadline
drops by one. These are body ticks, each treating a whole installed update
as one action. They exclude branch lookup time and the traversal to compute
a length for a deadline.

* Least partial meaning follows [finite delivery adequacy](recursive-execution.md).
  The positive-rate bound transports a finite logical delivery proved by
  list induction. Uniqueness in the partial result then identifies every
  selected answer (`meaning`). The induction supplies termination.
* The [seeded clock](recursive-author-trial.md) gives the residual or
  latched result at each physical time (`snapshot`, `observations`).
  Zero ticks preserve the start. One loads the first letter of 10 silently.
  Four leave an empty ready cursor at phase 2. Five return 2. This internal
  end differs from a session finish command. The latter and exhaustion
  during later feeds are covered by `subsequent`.
* `restart` equates every list of budgets with its sum on the actual
  residual and carries logical accounting. After the first tick, rebuilding
  from just the logical cursor would repeat the load.

A reader may prepay any prefix by folding it now. `agreed` proves the same
final result. The prepaid length is a second potential. In `schedules`
one interpretation has all of 10 left, another has already reached phase 2.
The composed potential is load debt plus twice the prepaid length.
`pause_credit` spends 5 down to 4 at the first load with zero logical ticks.
`sessions` first obtains the intermediate budgets, runs the second proof on
those very budgets, then pastes histories with their residual potentials.
These are finite existence witnesses. No runtime scheduler follows.

This distinction matters even for addition. `relation` identifies the
prefix relation with [signed prepayment](relational-refinement.md).
For jobs 7, −2, 4 the unpaid reading must advance on tick one. The fully
paid reading would return immediately if advanced while the worker is
still pending. `incompatible` rules out a common logical tick count.

## Repair under a changed input

Take a cut w | old xs. Like the [path repair](recursive-schedules.md) we
specify the changed source first. Replace old by x or remove it. Preserve
the phase of w, discard any load and resume ready on x::xs or xs. This
rebuilds the suffix, so even an edit immediately followed by a deletion
needs the correct remaining letters. For another edit establish its own
cut again.

`checkedPatch` compares the whole pending list and the supplied prefix
phase. It rejects a stale old bit, incompatible prefix and missing head.
A matching phase can stand for another prefix. The caller must authenticate
the source version, cut and closed bit independently if these matter.
Given a successful check, `checked` equates the two physical results at
their respective deadlines. Under exactly that cursor equality,
`after_edit` also gives every later command reply and projected residual
against the fresh word oracle, including the selected annotation. Neither
law preserves the old clock after migration. Closed sessions here inherit
their bit after the batch. The edit is an external correction, outside the
ordinary feed protocol.

For 1|00 and 0|00, three ticks reach loaded states with the same completed
phase 3. Delete the first pending zero and get 10 versus 00, phases 2
and 3. Replacing the pending one in 1|1 with zero also gives phase 2.
No function on completed phases implements deletion. Conversely fixing
a tail of three zeros hides even the difference between empty prefix and
prefix 1 under every one of these edits. Quantifying over tails changes
the answer. Delete with empty tail to recover all tests of the prefix.
Equal phases suffice by concatenation. This proves `reusable` in both
directions for live callers, without a minimality claim for a fixed tail.

The [changed-input comparison](repair-calculation.md) suggests separate
charges. As in [ordered recognition](ordered-recognition.md), one saved
run is useful at a known cut. Here there is no rank index, segment tree,
simultaneous batch validation or monotone deletion rule. Dirty work is the
whole new suffix. With k prefix letters and r new pending letters:

* Saving the cut from scratch costs k transitions, plus one load if
  interrupted there. Finding it by scanning costs k list cells. A supplied
  cursor avoids rediscovery. Computing the supplied packet phase tests
  at most three list constructors by its definition. Generic prefix
  verification by replay would cost k more transitions.
* Check up to the old pending length in bit comparisons plus the phase.
  Migration allocates a ready record, at most one new pending head for
  replacement and at most one reconstructed old head for a loaded cursor.
  Persistent lists can share the tail. Retaining both versions also keeps
  both heads where present, the old checkpoint and the supplied source
  evidence. Materializing each flat word separately costs its full length.
* Resume takes r installed transitions versus k+r from scratch, or
  2r+1 versus 2(k+r)+1 split ticks. Materializing a fresh concatenation
  copies k prefix cells. Both paths still deliver a phase and pay the same
  command execution and one reply per subsequent request. No table search
  or new installed rows are needed. At k=0 fresh replay avoids the extra
  check and saves all migration work. These are structural counts, excluding
  allocator details, Lean proof checking and machine time.

## Author work and decision

The [earlier queue comparison](recursive-fifo.md) used 85 and 80 nonblank
lines plus shared preparation. Both authors supplied the accounting identity.
Here 116 shared nonblank lines package the fold, schedule, history and
meaning, 46 queue lines include the signed control and 191 packet lines
include edits and counterexamples. Count imports and examples. These tasks
differ and reuse the existing accounting and grammar proofs. The new result
is a uniqueness argument for the proposed readout and a reusable schedule
proof. It removes guessing the queue correction and repeating the clock
argument. It leaves the choice of a list-preserving decoder, conservation,
the split and its potential, suffix ownership and the trusted edit boundary
with the author. No invariant search or new recursion syntax is warranted.
The next decision is whether retaining and sharing such state pays under
the caller's demands.

Replay from the repository development shell with discovery disabled.

~~~sh
lake build Examples.QueueCalculation Examples.PacketResume
~~~
