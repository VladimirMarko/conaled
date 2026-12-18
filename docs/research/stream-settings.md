# One clock argument in two settings

[Study #1339](https://github.com/VladimirMarko/conaled/issues/1339)
continues the [typed pull project](language-programme/projects/typedpull.md).
A consumer wants every second and every third reading, starting at zero,
paired in order. A monitor also wants the pending sample on interruption.
A second display needs only residues modulo six. We can share the clock
argument across all three. The display would be a poor place to implement a
deadline at six.

## What the calculation buys

Each producer starts at (0,0), reads the sum and simultaneously updates
(x,y) to (y,x+1). The left producer runs until a hit, then waits for the
right. The [sequence specification](../../experiments/expressions/typedpull/Loops.lean)
filters the two source meanings and takes their left-demand zip with the
identity postprocessor. The [ordinary Lean monitor](../../experiments/expressions/streamsettings/StreamClient.lean)
imports just Gaps. It runs the original pair producer for any list of budgets.
At six pulls it reports [(0,0)] and a pending 2. After a zero slice and one
more pull it reports [(0,0),(2,3)] and no pending sample.

[StreamLaw](../../experiments/expressions/streamsettings/StreamLaw.lean)
uses the open first-order equation calculus. Its two primitive symbols are
binary addition and a unary advance. The entire object argument is

    y + next(x) = next(y + x) = next(x + y).

The first step is an axiom. The second uses symmetry of addition under
advance. The proof tree composes these steps and needs neither a zero nor
associativity. The external Lean adapter supplies the two operations and the
two laws. Soundness gives the local projection equation for any inputs in
each model. In [the checks](../../experiments/expressions/streamsettings/StreamChecks.lean)
a second tree takes a detour through the inverse equation. It proves the same
claim but has six axiom occurrences against two. Pinning the tree would
distinguish them even though a consumer of the equation can use either.

[StreamModels](../../experiments/expressions/streamsettings/StreamModels.lean)
checks the following two routes.

* Interpret the proof independently in the naturals and in ZMod 6. Explicit
  construction of the second model fills four fields, including two law
  proofs. With an inferred commutative additive semigroup, the author supplies
  the carrier and increment to `additive` and repeats zero proofs. The two
  adapters agree definitionally. Associativity here is sufficient for shift.
* To compare actual readings across models, supply a map preserving addition
  and advance. The cast supplies both proofs. `Map.transport` compares
  running the compiled sum after update in the second model against mapping
  the first stack result. The local compiler theorem preserves arbitrary
  stack suffixes. The comparison keeps the second suffix and compares only
  the result. The map identifies zero and six. Validation in one model
  by itself gives neither the second model's laws nor this comparison.

[Pasting to the display](../../experiments/expressions/streamsettings/StreamBridge.lean)
needs more than the object equation. Over naturals, `eligible` obtains the
affine optimizer's existing column test from the local equation by
necessity. The optimizer still uses its general sufficiency proof. This
round trip lets the new proof feed the old interface without replacing the
ordinary decision procedure. The reductions cover both producers. The
existing filter, zip, block emission and stack simulation laws give
`agreement` for the sequence and `interrupted` for every history, including
the projected optional cursor. The explicit stack stores the held sample and
its validity flag. The checks compare ordinary deliveries for every history
from the installed start and compare the full and reduced images. Even the
first silent tick leaves different raw result records, nine and seven cells
including output fields.

The other setting runs the compiled local term at (0,a) to advance each
dial. That representation uses zero as a left unit. Its host scheduler
tests divisibility on representatives and maps any pending value too.
Because 2 and 3 divide 6, both gates commute with the cast. Two scheduler
cases (left active, right active) establish `change` at every cursor.
`external` pastes this simulation with the sequence map law and the natural
stack proof. Casting delivered pairs from the generated machine or the ideal
sequence gives the same meaning as running the dials. We have one object
derivation, one generic scalar stack proof and one additional scheduler proof
for the display. It still needs the gate calculation and both branch cases.
There is no automatic translation of the whole stack scheduler to ZMod.
No predicate on the dial can recover the cut at six for all inputs.

## Querying one provider file

From the development shell at the repository root, run

```sh
d=experiments/expressions/streamsettings
bash "$d/replay.sh"
```

Use the first printed evidence directory as `out` in the following commands.
Keep its trusted temporary dependency directories available.

```sh
for mode in run derive alternate explain cost; do
  lake env bash "$d/ask.sh" "$out" "$d/provider" "$mode"
done
lake env bash "$d/ask.sh" "$out" "$out/changed" explain
lake env bash "$d/ask.sh" "$out" "$out/changed" derive
```

[The request interface](../../experiments/expressions/streamsettings/StreamRequest.lean)
selects one of two installed offers through a single token. The shell accepts
only those names and fixed query modes. It is a presenter outside the proof.
Run, cost and explain import StreamRequest alone among the six new modules.
The replay calls them before compiling the theory. Run evaluates only the
selected image for slices [6,0,1,7]. Cost executes the first tick of both
images from their initialized states. Explain computes the left column test
and two next totals. Derive and the successful alternate request load the
three additional theory modules, including the bridge for both providers.
Derive prints the original proof and theorem signatures for twin or the
failure and fallback signatures for rapid. Alternate evaluates fourteen
display pulls for twin. Rapid declines this particular display with status
3. Changing the file selects a different offer, without changing Lean code.
The replay rebuilds StreamRequest in a separate directory and compares the
thin results with direct checked-module evaluations. Both builds share the
typed pull dependencies. Clean validation also builds the monitor and
checks. Full replay pays for all prerequisites, views and audits. These
module counts describe incremental obligations above the existing library.

| Provider | Delivered in 14 pulls | First tick full / selected | Display |
|---|---|---|---|
| twin | (0,0), (2,3), (4,6) | 105 / 91 | (0,0), (2,3), (4,0) |
| rapid | (0,0), (2,3) | 119 / 119 | declined |

The charges count executed stack instructions for one transition, excluding
setup, compilation, proof checking, and subsequent pulls. The changed left
step is (y+1,2x+1). Inputs (0,1) and (1,0) have total one and next totals
three and four. No function of the total alone advances it on all states.
Neither test state occurs on this run, since both coordinates are positive
after the first update. The obstruction leaves reachable-only solutions
open. The selected image keeps the ordinary left state and reuses the
right reduction, which the first pull never enters. The clean proof covers
all cut histories for this mixed layout too.

Keep the additive adapter and local law interface for experiments. A
setting must still justify each additional observation. Require that work
only when a consumer asks for transport. A general frontend, automatic
scheduler transport and a measured second-author usability result remain
open.
