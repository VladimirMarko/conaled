# One packet, two callers

At the first published revision of this file (#1475), the packet is the
binary word `10`. The two productions both consume a one followed by a
zero. Each has two Boolean annotations. List the left production before
the right and the preferred annotation before its opposite within each
production. Select the first success. Thus with preference true there are
four successes, one selected branch (left) and one selected pair
`(false,true)`. Every other word has zero successes. Failure on `1` leaves
a live prefix.

## Replay

Check out the milestone commit recorded on
[#1475](https://github.com/VladimirMarko/conaled/issues/1475). Follow
[installation](../installation.md) through `lake exe cache get`. Inside
`nix develop`, run these from the repository root.

```sh
lake build Examples.PacketParser
lake build Examples.PacketRecognition
lake build Examples.PacketWitness
lake env lean --stdin <<'LEAN'
import Examples.PacketRecognition
import Examples.PacketWitness
open PacketParser SquareKit.FiniteService
#eval run Recognition.service (0,false) interruption
#eval run Witness.service ((0,1),false) interruption
#eval run (oracle (chosen true)) ([],false) interruption
#eval successes true [true,false]
LEAN
```

Each client imports only the [packet library](../../Examples/PacketParser.lean)
directly. The library imports the [previous stack client](../../Examples/CommandChange.lean).
No registry, search, synthesis or sibling client is required. The public
invocation is Lean source on stdin against Lake-built modules. Testing
installation outside the source checkout belongs to #1484.

The six commands offer `10` with budget one, inspect, offer `0` with zero
budget, offer it again with budget one, finish and offer `1`. Expect
exhausted, waiting, exhausted, waiting, finished, finished. The caller
gets the zero back on commands one and three and the one on command six.
Only the fourth request turns failure into success. Closing preserves the
answer. The three final checkpoints contain phase 2, phase 2 with policy
register 1, and the word `10` respectively, each with a closed bit.

## What the squares check

The hand-written intent `successes` specifies order. `enumerates` checks
membership in both directions against native parses and `distinct` rules
out duplicates. `faithful` checks injectivity of the branch and annotation
encoding at a fixed word, using uniqueness of the concatenation split.
A caller who needs the dependent decision must also know the word.
The native [parser](../../Applications/Languages/Parser.lean) chooses
left first and uses the supplied Boolean in each scale. `selection`
checks this choice independently on every word. Neither direct parser
enumerates the four alternatives.

The source checkpoint is a word and a closed bit. `consume` counts one
letter per unit and `request` specifies the status, leftover and next bit.
Inspect consumes nothing. Finish is permanent. Empty live chunks wait
even at zero budget. The caller owns the leftover. All histories here
are finite with arbitrary natural budgets.

* **Ordinary Lean.** Reparse after extending the word. `planned` relates
  the [session plan](../../Applications/Languages/ParserSession.lean)
  to recursive consumption. The [append law](../../Examples/CommandParser.lean)
  gives the resulting word. `reference_eq` and `ordinary_eq` give equality
  of steps with the independent oracle, hence identity on checkpoints.
* **Emitted code.** The handwritten phase classifier assigns 0 to empty,
  1 to `1`, 2 to `10` and 3 to the dead remainder. The earlier typed
  branch block and its proof `accepts` already track this transition
  with a policy register. We change the observer since phase 1 used to
  succeed. [Recognition](../../Examples/PacketRecognition.lean) uses
  `reduced` to drop the register and tests phase 2.
  [Witness](../../Examples/PacketWitness.lean) keeps the register and
  reads the left tag and its annotation at phase 2. Each client proves
  its own readout equation using `accepted`. The state map preserves the
  closed bit. It sends words to phases, with no general inverse.
* **Composition.** For each command, stepping the mapped state returns
  the oracle reply and the map of its next state. `compile` pastes the
  planner and append proofs with [lower](../../Applications/Stack/CommandDriver.lean).
  The driver generates a closed test, calls and a return. The calls execute
  [emitted blocks](../../Applications/Stack/StreamBlocks.lean). Planning,
  input encoding, interpreter recursion, event lists and final readout
  remain host operations. [cuts](../../SquareKit/FiniteService.lean)
  lifts both squares to all replies and the mapped residual. Apply again
  from there for any continuation. `future` gives equality of all future
  witness replies via coinduction.

Loading the opposite policy passes even the branch test on every word
(`stale_branch`) but fails exact resumption from `1`. Conversely, changing
the policy after closing on empty leaves **every future reply** unchanged
while changing the checkpoint (`closed_policy`). These controls distinguish
the observations without assuming injectivity of the entire machine.

## Baseline and change protocol

Freeze the three modules above, invocation, import graph, oracle and
literal histories at the published #1475 commit. Keep later versions by
commit. Before the #1484 trial, pin the updated public inputs and tools
again and record differences from this baseline. Keep public examples
separate from held-out tests.

1. Give fresh independent setters separate grammar or policy, provider
   representation and caller observation tasks. Before authors start,
   seal the intended answers, negative controls and migration expectations
   by hash outside their worktrees. Include a change preserving replies
   while altering inspected evidence, stale same-typed selection and a
   lookup acquiring a dependency visible on a later edit. Setters choose
   the actual edits. Keep answers and other submissions hidden until all
   attempts are frozen.
2. Rotate maintainers in isolated contexts. Match revision, model and
   effort, toolchain, documentation, examples and time allowance across
   ordinary and assisted routes. Allow 30 minutes and six submitted
   checks per arm. Vary only access to the studied assistance. Record
   exposures and deviations. Require predictions before running repairs.
   Apply provider and caller edits in both orders with a saved checkpoint,
   and test the grammar change separately. If both pass immediately use
   one further held-out combined change under the same limits.
3. Score each obligation separately against the sealed oracle and clean
   replay. Check resolution and inferred evidence, separate imports,
   installed run, ordered replies, checkpoint migration and continuations.
   Require proofs for universal claims. Record unsupported requests,
   invalid evidence, timeouts and runtime failures separately. Reveal and
   publish inputs, hashes, attempts, clean goals, diagnostics and repairs.
4. Count declarations changed, repeated obligations, forced edits, reused
   proofs, checks and failed lookups. Record supplied context and retained
   artifacts in bytes, wall seconds separately for setup, discovery,
   checking, audit, waiting and execution. Count emitted calls per command,
   executed calls per consumed letter, replies per command and retained
   logical fields separately from allocation. Include installation, invalidation and reporting separately.
   Mark unavailable measures. No human productivity inference.

Each service emits three call nodes, one in the live arm of each of
commands one, four and six. Only two execute, one per consumed letter.
The sixth request takes the closed arm. Each service returns six replies
and retains a closed bit. Recognition keeps one phase register and
witness selection keeps two scalar registers. These counts omit stack
and event storage and make no elapsed-time or minimality claim. Retain the direct path and local laws from
[#1449](codata-generality.md), [#1450](parser-session.md) and
[#1452](compiled-commands.md). #1425 owns wider parser observations,
#1424 installation and #481 frontend admission. #1476 must calculate a
classifier and test stronger demands before adopting a reduction.

The [previous synthesis](compiler-programme.md) predates #109's
[interruptible FIFO](interruptible-fifo.md) and
[relational histories](relational-refinement.md) at 8c6d470a.
Keep functional maps for this total service. For #1480 check the actual
intermediate schedule across cuts and carry potential when one physical
residual has several logical readings. Recheck #109 before that study and
adoption. The relational law alone supplies no unique decoding. The independent
decoder transfer through #1487 must also distinguish ties from minimum
scores as in #1469.

The [#1488 stream result](relational-streams.md) covers pure nonhalting
producers with related emissions. Recheck productivity after filtering.
Here a call returns even on an unsuccessful prefix, and finish closes
the session. No unbounded stream delivery assumption enters the square.

The first decision to derive is the handwritten phase map. Can a finite
grammar and a caller's readout determine both its transitions and the
distinctions it must preserve? Test the result against a changed witness
demand and the [#1471 code residuals](../../Applications/Matroid/CodeResiduals.lean).
