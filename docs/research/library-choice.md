# Add a realization by importing mathematics

For #1370 keep the ordinary compiler, optional typed arguments and
explicitly reviewable provider choices. The new opportunity was a law
about arithmetic. Its useful compiler interface already existed in
[#1206](../../experiments/expressions/typedpull/Reduction.lean).

## What the independent author supplied

I chose a [paired iteration](../../experiments/expressions/providers/Project.lean)
with a weighted read, checked its ordinary compilation and froze it
(SHA-256 `68ff18b44df40d9397a3b1e789eb6f7f651db98be9ec33ffcbc3914251db61d2`)
with the compiler at `8c2836da`. The second author, an independent agent,
received the project, the request for a scalar reduction for every seed
and policy, the build command and a request for a separate general law.
The author supplied the [50-line import](../../experiments/expressions/providers/Weights.lean)
on the first checked attempt. I provided the client, transfer and
installation tests. This tests independent extension of a deliberately
chosen example with a known signature. It measures neither general
discovery ability nor unaided interface design.

* In mathematics, `weighted_update` is an equation on arbitrary affine
  rows. The caller gives a read row, two simultaneous update rows, a
  multiplier and an offset, then checks two coefficient equalities and
  a bias equality. No streams or compilation occur in the statement.
* Here the simultaneous update is `(2y, x+y+1)`. Equal sums at
  `(1,0)` and `(0,1)` give next sums 2 and 4. The old all-state sum
  criterion really fails. Yet `w = x+2y` evolves as `2w+2`.
  Three reflexive equalities instantiate the new law.
* The library builds the typed scalar seed and update, uses
  `Row.sound`, `offset_eq` and `scale_eq` to interpret them and proves
  that every policy sees the same value for stopping and filtering.
  The author repeated the policy split from `Counter.reduce`. The
  [caller](../../experiments/expressions/providers/Caller.lean) passes
  `offer` explicitly, keeps the right loop and postprocessing intact,
  and reuses `small_sequence` and `small_replay`. The former compares
  ideal sequences. The latter preserves ordered replies and the projected
  cursor at arbitrary cuts, including empty budgets, held values and halt.
  It applies with either provider. No compiler or original project edits.

The concrete left policy takes multiples of three below 62. The right
counter advances by `(y,x+1)` and takes multiples of three below eight.
From zero, five pulls leave the first pair `(0,0)` delivered, six held,
left summary 14 and right state `(1,1)`. After 13 pulls the pairs are
`(0,0), (6,3), (30,6)` and the machine has halted. Handwritten Lean
`manual` computes outputs directly on coordinates. It agrees with the
reduced executable at budgets zero through 14. The formal comparison
uses the frozen typed source for arbitrary seeds and histories.

## What is selected and paid for

[Replay](../../experiments/expressions/providers/providers.py) installs
the project first, then the library and explicit caller. A second module
exports `Full.offer` with the same short name using `retainLoop`.
The optional selector tries a supplied order, filtering by the request
for the first coordinate. The reduced state cannot recover it on all
states. Both `(2,0)` and `(0,1)` project to two. With just the reduced
library, requesting this observation leaves no candidate from this list.
Lean separately rejects the ordinary affine sum premise. No conclusion
about all other representations follows.

The pin stores module, namespace, observation and the recursive
[#1348 receipt](installed-pull.md). Replay checks membership, eligibility
and the receipt, then installs an explicit application without running the
selector. Inspect `Chosen.lean` and `Chosen.log` for the concrete seed,
gate, chosen definition, seed law, simulation and history proof.
Changing the priority reverses fresh selection but reuses the pin with
zero builds. Removing the selected import refuses replay even with the
other offer available. A full-state request gets a separate checked
first-coordinate projection. Replacing one reflexive arithmetic proof
by decision invalidates the old weighted pin and caller, leaves the
full client usable and produces identical printed code and trace after
explicit repinning. Removing the weighted object invalidates the new
client while the project receipt still verifies.

| Left implementation | Seed instructions | Tick listing size | Seed plus 13 executed ticks |
|---|---:|---:|---:|
| Ordinary | 47 | 510 | 1,814 |
| Weighted | 38 | 449 | 1,565 |

Python independently executes the printed instructions, compares returned
cells and instruction charges at each tick, then checks the projection
of every resulting state. The reductions here count stack instructions
with unit arithmetic, excluding installation. [Branch binding](https://github.com/VladimirMarko/conaled/issues/1351)
remains unchanged. This fixture uses trusted flat imports and a fixed
external environment, with no persistent registry, adversarial inputs
or concurrent writers. The observation filter is handwritten. Lean
checks the actual program and witness, not the search order.

## Transfer to Boolean circuits

The second [library](../../experiments/expressions/providers/Boolean.lean)
factors the emitted state out of a sum case. It tests the left payload
to choose the captured state or its negation. The right payload is
negated directly. The [handwritten Lean function and ordinary table
compiler](../../experiments/existing-language-frontends/finite/Bridge.lean)
are unchanged. Constructor cases check the function on all inputs.
The installed reactive theorem checks every canonical finite word and
final state. For both seeds checked tick work falls from 913 to 211
under the circuit model including admission. These units differ from
stack instructions. The transfer needed a typed sum body, a fresh step
proof and an application of `Source.run_correct`. The dependency checker
transferred unchanged. A new library comment alone invalidates the
consumer while the ordinary bridge stays valid. This second trial uses
explicit imports only. Neither study calls for a shared registration
language.

Run `bash experiments/expressions/providers/replay.sh` in the development
shell. It replays the prior pull chain and prints the evidence directory.
Installation counters report files and receipts separately. Reads count
the installer's validation reads, excluding the elaborator, dependencies
outside the fixture and execution. There is no native speed claim.

One local run occupied 46,923 bytes of source, objects and logs for the
project, 335,000 after the explicit caller and 371,526 with both providers
and the generated choice, plus 1,606 receipt bytes at that point.
Reordering still read 678,104 bytes for validation. The proof edit rebuilt
three modules across the new selection and caller and read 1,893,864
bytes including checks. An in-memory pin saves search and can still incur
substantial checking costs. The last stage built Bridge, Boolean and
Consumer, then rebuilt Boolean and Consumer. The standalone audit covers
the final eight modules. Intermediate variants are elaborated separately.
