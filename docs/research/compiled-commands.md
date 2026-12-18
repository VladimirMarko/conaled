# What can a parser and a clock compile together?

For [#1452](https://github.com/VladimirMarko/conaled/issues/1452) the
shared input is a finite command protocol, a typed stack transition and
a host observer. The command plan describes the input word to process
and the metadata to return in each closed or live state. A clock uses a
dummy bit per pull. A parser consumes the actual bits.

## Two local obligations

[The driver](../../Applications/Stack/CommandDriver.lean) takes an encoding
of states. For every input, stepping an encoded state must give the same
event and the encoded successor. For any event list and status, reading
the encoded state must give the source answer. With these premises
`lower` gives the square on requests. [Finite service](../../SquareKit/FiniteService.lean)
then gives all histories, including the final encoded checkpoint. Equality
of entire behaviours uses uniqueness into the history-indexed reply object.
No progress of an unbounded internal search follows.

Each request generates a closed test, a sequence of calls for each arm
and a return. The interpreter collects events in reverse and reverses
once on return. The body uses [typed emission](../../Applications/Stack/StreamBlocks.lean)
and executes the resulting flow. The host supplies the initial state, request
plan, word expansion, interpreter recursion, event buffers and observer.
Generating words proportional to the budget makes this a poor target for
large sparse requests. The [earlier loop](pull-driver.md) has dynamic
control but expects the paired pull layout. The scalar compiler and local
simulation technique from [typed pulls](language-programme/projects/typedpull.md)
survive the change. The new code does not derive the body from arbitrary
Lean functions.

## Two clients

* [Clock](../../Examples/CommandClock.lean). A reference pair of filtered
  counters chooses the left until it has a sample. The block uses two
  totals, a flag and the saved value. The proof covers both filter periods
  including zero. Six pulls at periods two and three leave (3,3,1,2).
  Zero more preserves it. One more emits (2,3). Closing prevents further
  advances. This compares the actual paired transition of the
  [sequence study](language-programme/projects/fusion.md).
  [The two-model study](stream-settings.md) (#1339) derives the projection
  from two registers to their sum using addition and advance laws. Moving
  the scheduler to residues modulo six also requires both gates to respect
  that quotient. Here the reference already uses natural-number totals.
  `CommandClock.simulation` directly checks how to encode the pending
  sample and which counter advances. It assumes neither a model map nor
  the divisibility conditions needed to transport the gates.
* [Parser](../../Examples/CommandParser.lean). The author selects a tagged
  singleton and supplies a block for the empty, accepted and dead phases.
  Every history agrees with [native replay](parser-session.md) after
  encoding the answer. The caller knows the consumed word from its own
  requests and the returned suffixes. At a fixed word the encoding is
  injective because singleton evidence contains only a proof. The machine
  returns the selected tag. No host call to the native parser occurs in
  compiled execution. The caller would need its word to reconstruct a
  dependent witness. A caller demanding raw input history cannot in general
  obtain it from the phase.

Recognition permits dropping the runtime tag register. A transition that
flips the tag passes that weaker observation and fails the exact one.
The refusal theorem rules out a **uniform** reconstruction from the phase.
A separately supplied constant tag would change the question.

## Independent edit

After the driver, parser and clock files were frozen, a second session
chose a union of [true] tagged t and [true,false] tagged !t. It asked to
observe just the branch, including at an exhausted cut. The original
implementer wrote [the change](../../Examples/CommandChange.lean). The
three frozen files remained byte-identical.

| Request with t true | Branch | Tag | Returned input | Status |
|---|---|---|---|---|
| Offer true, false with budget 1 | Short | True | false | Exhausted |
| Inspect | Short | True | Empty | Waiting |
| Offer false with budget 0 | Short | True | false | Exhausted |
| Offer false with budget 1 | Long | False | Empty | Waiting |
| Finish | Long | False | Empty | Finished |
| Offer true with budget 1 | Long | False | true | Finished |

Ordinary Lean needs a union, scaling and concatenation. Compilation additionally
requires a four-phase classifier, branch block, witness encoding and proofs
that the split is unique and that phases advance correctly. The observer
inverts the initial tag on the long branch. A wrong branch would be invisible
to acceptance alone. The projection proof covers arbitrary request lists and
initial registers. Restoring both tags from the branch alone is impossible.
A failed proof exposes a missing equality in Lean. There is no grammar-specific
diagnostic or automatic classifier synthesis.

Run `lake build Examples.CommandChange Examples.CommandClock`. For executable
replay put these commands in a temporary Lean file and run it with
`lake env lean` after the build.

```lean
import Examples.CommandChange
import Examples.CommandClock
open CommandDriver SquareKit.FiniteService CommandChange
#eval run (driver CommandParser.protocol rich output) ((0,1),false) testWord
#eval run (reference CommandParser.protocol CommandParser.extend (direct true)) ([],false) testWord
#eval run (driver CommandParser.protocol small branch) (0,false) testWord
#eval run CommandClock.demo ((0,0,0,0),false) [.pull 6,.pull 0,.pull 1,.close,.pull 2]
```

Retain the shared driver law and the finite service interface. Keep the
classifiers and low-level register layouts visible to authors of new
lowerings.

The [separate installation study](installed-pull.md) (#1348) separates
the callable operation, its certificate and an optional inspection record.
For a recognition caller, `discard` licenses replacing the tagged atom
machine with its phase alone. For the union, `projected` permits the same
change for a branch caller, including the unused input, status and projected
checkpoint. Each certificate must cover the actual replacement and its
requested observation. Both `refusal` proofs explain why a caller of the
exact witness interface still needs the tag or equivalent evidence.
Inspection of the chosen code or proof can distinguish replacements even
when the projected histories agree. No comparison here authorizes reusing
an inspection record, migrating a checkpoint across edits or claiming a
native runtime guarantee.
