# Prepare a compiler switch while the journal grows

An owner changing from first to last binding can check an immutable
snapshot while still accepting requests. **At activation the owner
must cover every old commitment**, including requests interrupted
after commit. The [unknown cut](switch-rank.md) required a rank among
disagreements. Here the owner knows the boundary. Every committed record
at activation was produced by the first rule, so the disagreement guide
itself is the inversion guide. Later records get a false flag.

## What can be prepared

A [prepared job](../../Examples/StylePrefix.lean) carries a base journal
and a flag for every entry. Its proof ties those flags to that exact
ordered snapshot and to the fixed pair of resolvers. Preparation reads
a consistent snapshot. A serialized owner then takes the following steps.

1. Seal the current journal against further commits during activation.
2. Compare the entire base with the corresponding prefix of the sealed
   journal. This checks order, session, request ID and captured program,
   including the original lines, scope, theme and service. Reject a
   mismatch or a shorter journal. No clock or length comparison alone
   identifies that prefix.
3. On success check the additional captures and append their flags.
   Commit the last-binding phase together with the complete flagged
   archive before acknowledging the change.

`finish_iff` characterizes exactly when this policy accepts and what it
returns. Exact prefix equality suffices for reuse. Other policies might
reuse some flags even after replacements, given separate evidence.
`grows` proves that arbitrary attempts through the old capture writer
preserve the prefix. The proof follows `Exact.store` through admission
and publication. Refusals, conflicts, replays and interruptions before
commit leave the journal unchanged. A new commit before a lost reply
still extends it. Under trusted append-only ownership a caller that already
knows the suffix can use `extend` directly. The executable owner here
checks the prefix, so even a job from an unrelated snapshot can be offered.

## What survives interruption

[The owner](../../Examples/StyleHandoff.lean) accepts two actions, a typed
packet offer and an activation attempt with a prepared job. In the first
phase the reference retains full saved responses and uses the ordinary
shared packet checker. At a valid activation the reference extracts the
admitted values directly. The implementation retains captures and uses
the checked flags. `decode_align` recovers the first-rule values via
[Boolean inversion](historical-evidence.md). In the last phase the
reference runs `Remote.spec` and the flag reader reconstructs values on
demand. Exact retries must match the historical commitment. Fresh requests
and different captures at occupied keys must satisfy the new rule.

`Represents.history` preserves every reply and the state relation after
any list of actions. `continued` starts with a full log and its capture
projection and compares reads at every key. Applying it to any prefix
also covers intermediate reads. The proof does not assume unique keys
or successful packets. Both owners use the same atomic commit outcomes.

| Restart point | Recovered state | Next activation |
| --- | --- | --- |
| During preparation or before activation commits | Old journal, still first binding | Reuse a valid job, including any intervening suffix, or recompute from scratch. |
| After commit but before the reply | Last binding with complete flags | Report already active and preserve all later writes. |
| After acknowledgment | Same phase and data as after commit, plus subsequent commitments | Same treatment of duplicate activation. |

`resume` covers arbitrarily many old attempts while a job is outstanding.
`restart_iff` compares finishing that job with preparing the entire
sealed journal again. Losing a job before activation can cost work but
cannot change a successfully rechecked result. An interruption during
preparation is modeled by dropping the private job. Only complete jobs
with their proof are offered. A stale activation is refused before any
commit attempt. Once active, `retry_active` protects all intervening admissions against
any repeated activation.

This is a transition model. It assumes that an interruption recovers the
committed phase and its matching data, and that requests cannot slip
between validation and commit. It supplies no lock implementation,
durable encoding, authentication of untrusted jobs or proof of physical
crash recovery. It does not permit rollback.

## Controls and pause costs

[Checked cases](../../Examples/StyleHandoffCases.lean) start with one
compatible capture. The same interruption reply leaves one entry before
commit and two before acknowledgment. In the second case a newly committed
lookup disagrees between the resolvers. Even with the correct new positions,
using the old rank zero refuses the exact retry. Reusing the checked prefix
and inspecting the suffix replays it. A different capture with the same
key and length of journal makes the prefix test fail. A compatible append
also invalidates an exact-snapshot policy but permits extension.

The longer trial interrupts activation before commit, permits a compatible
write, interrupts activation again after commit and then admits a new
lookup. Retrying activation returns `already`. The two lookups on identical
programs show false and true respectively. Dropping the phase and treating
the mixed archive as entirely old changes the second display to false.
The trial also exercises historical and current retries, bad metadata
and a conflicting capture.

| Policy | Preparation | Work while sealed |
| --- | --- | --- |
| Check everything at the stop | None | Align every committed record. |
| Accept only an unchanged snapshot | Align the base | Compare with the entire journal. On growth reject and start again or fall back to the full check. |
| Extend a validated prefix | Align the base | Validate the prefix, find the suffix, align it and concatenate. |

For two deep captures the preparation inspects 130 bindings. The suffix
has one disagreeing lookup and one program with no named operation, costing
three more binding inspections. The full check inspects 133. The unchanged
policy would discard the preparation on growth. A rejected prefix spends
zero additional binding probes on alignment. It can still spend substantial
work comparing captures. `measured_eq` ties the instrumented result to
`finish`. `probes` splits the total for any appended suffix.

These counts exclude scanning operations to find named uses, constructing
flags and comparing programs. In this list implementation length, take
and drop can walk the prefix and take can copy its spine. Comparing
captures may traverse all their data. Concatenation copies prefix list
structure and `extend` describes both the extended journal and its flags.
Repeated failed activations can repeat validation and suffix work, and
an unbounded suffix can still require an unbounded pause. The experiment
moves binding checks off the final path without establishing a wall-time
speedup or a bound independent of prefix size.

## Replay

```sh
lake build Examples.StyleHandoffCases
lake env lean --stdin <<'LEAN'
import Examples.StyleHandoffCases
open StyleRepair.Publication Handoff Evolution
#eval costs
#eval (boundary .beforeCommit |>.length, boundary .beforeAck |>.length)
#eval (retry (Switch.align Evolution.captures),
  retry (Switch.reconstruct (Switch.align Evolution.captures) (Switch.rank job.base 1)))
#eval trace.1
#eval (inspect trace.2 newUse.key,inspect trace.2 fresh.key,inspect wrongRestart fresh.key)
LEAN
```
